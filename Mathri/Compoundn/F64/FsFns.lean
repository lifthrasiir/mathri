/-
The certified binary64 `compoundn` with a fast path of `Mathri.Pow.F64.CR.FastRed` on the reduction
`cnRed`, with the inputs of `Mathri.Compoundn.F64.Tiny`, in front of a whole certified program, called cold:
`compoundnCR`, `compoundnPN`, `compoundnIn`. They answer `n = 0`, and the first and last `n = 1`, beside the kernel
(`Mathri.Compoundn.F64.One`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.FsRed
public import Mathri.Compoundn.F64.Tiny
public import Mathri.Compoundn.F64.One
import Mathri.F64.EFT
import Mathri.Pow.F64.Far
public import Mathri.Pow.F64.CR.FastFns
import Mathri.Compoundn.Patch
import Mathri.Pow.F64.CR.DdStage

@[expose] public section

namespace Mathri.Compoundn.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow Mathri.Pow.F64 Mathri.Pow.F64.Fs
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK rpow_lt_ovf)

theorem compoundnEnds_patch {f f' : Binary64 → BitVec 64 → Binary64} (h : CompoundnEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ cnW.evalP P0 (.cons n (.cons x .nil)) = true) : CompoundnEnds64 f' :=
  CompoundnEnds.patch h nan_fin64 fun x n => (H x n).imp_right fun g => by
    exact cnW_dom g

/-- The guard keeps `x < -1` out. -/
theorem cnWz_nb {x : Binary64} {n : BitVec 64} (h : cnWz.evalP P0 (.cons n (.cons x .nil)) = true) :
    ¬ ((ExecFloat.Binary.isFinite x = true ∧ val x < -1) ∨ (PInf ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite x ∧
      PNeg ExecFloat.Binary.toNatBits pw64 x)) := by
  obtain ⟨fx, x1, -⟩ := cnWz_dom h
  rintro (⟨-, g⟩ | ⟨⟨g, -⟩, -⟩)
  · linarith only [g, x1]
  · rw [show ExecFloat.Binary.isFinite x = true from fx] at g; cases g

/-- As `compoundnEnds_patch`, on the guard without `n ≠ 0` and the value `1` for `n = 0`. -/
theorem compoundnEnds_patchZ {f f' : Binary64 → BitVec 64 → Binary64} (h : CompoundnEnds64 f)
    (H : ∀ x n, f' x n = f x n ∨ (cnWz.evalP P0 (.cons n (.cons x .nil)) = true ∧
      (n = 0#64 → f' x n = d64 0x3ff0000000000000))) : CompoundnEnds64 f' :=
  compoundnEnds_patch h fun x n => by
    rcases H x n with g | ⟨g, g0⟩
    · exact .inl g
    · by_cases hn : n = 0#64
      · left; rw [g0 hn, hn]; exact (h.1 x (cnWz_nb g)).symm
      · exact .inr (cnWz_of g hn)

/-- `2^X` is the power. -/
theorem cnRed_X {x : Binary64} {n : BitVec 64} (hx : -1 < val x) :
    (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = (1 + val x) ^ n.toInt := by
  have h : 0 < 1 + val x := by linarith only [hx]
  have h : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (1 + val x)) = powR (1 + val x) n.toInt :=
    (pd_rpow h).symm
  exact h.trans (powR_int _ _)

private theorem ulp_pos' (v : ℝ) : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)

private theorem cnG_gt {x : Binary64} {n : BitVec 64} (h : cnG.evalP P0 (.cons n (.cons x .nil)) = true) :
    -1 < val x := by
  linarith only [(cnG_dom h).2.1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]

variable {T E : List (BitVec 64)}

/-- What a fast path of `compoundn` promises where `g` holds. -/
def CompoundnKOK (g : Exp [.u64, .f64] .bool) (k : Exp [.u64, .f64] (.tup [.f64, .u64])) (p : ℤ) : Prop :=
  k.hasFail = false ∧ ∀ (x : Binary64) (n : BitVec 64),
  g.evalP P0 (.cons n (.cons x .nil)) = true → (k.evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64 →
    Close64 (k.evalP P0 (.cons n (.cons x .nil))).1 ((1 + val x) ^ n.toInt) p

theorem compoundnP0_ok (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {p : ℤ}
    (hp : 0 ≤ p) (nf : Bool := false) : CompoundnKOK cnG ((cnRed T nf).p0 E nf) p :=
  ⟨(cnRed T nf).p0_nf E nf, fun x n hg h => by
    have := Red.p0_spec nf (cnRed_ok hT nf) hE hE' hp hg h
    rwa [cnRed_X (cnG_gt hg)] at this⟩

/-- On the wider guard. -/
theorem tiny1_close {c g : Exp [.u64, .f64] .bool} {k : Exp [.u64, .f64] (.tup [.f64, .u64])} {p : ℤ} (hp : 0 ≤ p)
    (hk : CompoundnKOK g k p) (hg : ∀ (x : Binary64) (n : BitVec 64), cnW.evalP P0 (.cons n (.cons x .nil)) = true →
      c.evalP P0 (.cons n (.cons x .nil)) = true → g.evalP P0 (.cons n (.cons x .nil)) = true)
    {x : Binary64} {n : BitVec 64} (hW : cnW.evalP P0 (.cons n (.cons x .nil)) = true)
    (h : ((tiny1 true c k).evalP P0 (.cons n (.cons x .nil))).2.1 = 0#64) :
    Close64 ((tiny1 true c k).evalP P0 (.cons n (.cons x .nil))).1 ((1 + val x) ^ n.toInt) p := by
  have x1 := (cnW_dom hW).2.1
  have := tiny1_spec (P := fun z v => Close64 z v p) hW (fun g h => by rw [cnRed_X x1]; exact hk.2 x n (hg x n hW g) h)
    (fun z X fz r _ => .inl ⟨fz, by
      have u := faithful (z := (2 : ℝ) ^ X) (s := (2 : ℝ) ^ X)
        (by rw [sub_self, abs_zero]; exact div_nonneg (ulp_pos' _) (by norm_num))
      rw [r] at u
      exact u.trans (le_mul_of_one_le_left (ulp_pos' _) (one_le_zpow₀ (by norm_num) hp))⟩)
    (fun _ => high_close p) (fun _ => low_close hp) (fun _ z u X fz vz e => .inl ⟨fz, by
      rw [vz]
      exact (faithful e).trans (le_mul_of_one_le_left (ulp_pos' _) (one_le_zpow₀ (by norm_num) hp))⟩) h
  rwa [cnRed_X x1] at this

def compoundnPN (c : Exp [.u64, .f64] .bool) {g : Exp [.u64, .f64] .bool} {k : Exp [.u64, .f64] (.tup [.f64, .u64])} {p : ℤ} (hk : CompoundnKOK g k p) (hp : 0 ≤ p)
    (hc : c.hasFail = false) (hg : ∀ (x : Binary64) (n : BitVec 64), cnW.evalP P0 (.cons n (.cons x .nil)) = true →
      c.evalP P0 (.cons n (.cons x .nil)) = true → g.evalP P0 (.cons n (.cons x .nil)) = true)
    (name slowName thm : String) (C : CertifiedCompoundn) (hC : C.p ≤ p) : CertifiedCompoundn where
  fn := ⟨name, front1x cnWz is0 (.f64 0x3ff0000000000000) (tiny1 true c k) slowName C.fn.body⟩
  p := p
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1x cnWz is0 (.f64 0x3ff0000000000000) (tiny1 true c k) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_eval cnWz slowName (tiny1 true c k) _ _ C.fn.body _
    refine ⟨fun x n hd => ?_, compoundnEnds_patch C.sound.2 fun x n => ?_⟩
    · rw [e]; split_ifs with h1 h
      · exact absurd (is0_iff h1.2) hd.2.2.2
      · exact tiny1_close hp hk hg (cnWz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩) h.2
      · exact (C.sound.1 x n hd).mono hC
    · rw [e]; split_ifs with h1 h
      · left; rw [is0_iff h1.2]; exact (C.sound.2.1 x (cnWz_nb h1.1)).symm
      · exact .inr (cnWz_of h.1 fun g => h1 ⟨h.1, decide_eq_true g⟩)
      · exact .inl rfl
  noFail x n := by
    refine (front1x_fails cnWz slowName rfl (tiny1 true c k) (tiny1_nf hc hk.1) is0 rfl _ rfl C.fn.body _).trans ?_
    split_ifs
    · rfl
    · rfl
    · exact C.noFail x n

variable (hT : ddTabOK T = true) (hE : p0TabOK E = true) (hE' : ddExpOK E = true)

def compoundnCR (name slowName thm : String) (C : CertifiedCompoundnCR) (nf : Bool := false) : CertifiedCompoundnCR where
  fn := ⟨name, front1x cnWz cnQ cnOne (tiny1 false cnX ((cnRed T nf).cr E nf)) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Fn2ND.run ⟨name, front1x cnWz cnQ cnOne (tiny1 false cnX ((cnRed T nf).cr E nf)) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_eval cnWz slowName _ _ _ C.fn.body _
    have hf : ∀ x n, Fn2ND.fails ⟨name, front1x cnWz cnQ cnOne (tiny1 false cnX ((cnRed T nf).cr E nf)) slowName
        C.fn.body⟩ x n = _ := fun x n => front1x_fails cnWz slowName rfl _ (tiny1_nf rfl ((cnRed T nf).cr_nf E nf)) cnQ rfl
          _ rfl C.fn.body _
    have cW : ∀ {x : Binary64} {n : BitVec 64}, CompoundnDom64 x n → cnWz.evalP P0 (.cons n (.cons x .nil)) = true →
        cnW.evalP P0 (.cons n (.cons x .nil)) = true := fun hd h => cnWz_of h hd.2.2.2
    refine ⟨fun x n hd hF => ?_, compoundnEnds_patchZ C.sound.2.1 fun x n => ?_, fun x n h1 => ?_⟩
    · rw [hf] at hF; rw [e]
      split_ifs at hF ⊢ with h1 h
      · obtain ⟨fX, -, hX, g⟩ := cnQ_dom h1.1 h1.2
        rw [g]; exact cnOne_spec fX hX
      · have := tiny1_spec (P := RN64) (cW hd h.1) (fun g => Red.cr_spec nf (cnRed_ok hT nf) hE hE' (cnG_of x n (cW hd h.1) g)) (fun z X fz r hX =>
          ⟨fun _ => ⟨fz, r.symm⟩, fun g => absurd g (not_le.2 hX)⟩)
          (fun _ => high_rn) (fun _ => low_rn) (fun g => absurd g (by decide)) h.2
        rwa [cnRed_X hd.2.1] at this
      · exact C.sound.1 x n hd hF
    · rw [e]; split_ifs with h1 h
      · exact .inr ⟨h1.1, fun hn => cnOne_zero hn⟩
      · by_cases hn : n = 0#64
        · exact absurd ⟨h.1, cnQ_zero hn⟩ h1
        · exact .inr ⟨h.1, fun g => absurd g hn⟩
      · exact .inl rfl
    · rw [hf]; split_ifs
      · rfl
      · rfl
      · exact C.sound.2.2 x n h1

def compoundnIn (name slowName thm : String) (C : CertifiedCompoundnIn) (nf : Bool := false) : CertifiedCompoundnIn where
  fn := ⟨name, front2x cnWz cnQ cnOne2 (tiny2 ((cnRed T nf).enc E nf)) slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have e : ∀ x n, Exp.evalP P0 (front2x cnWz cnQ cnOne2 (tiny2 ((cnRed T nf).enc E nf)) slowName C.fn.body)
        (.cons n (.cons x .nil)) = _ := fun x n => front2x_eval cnWz slowName _ _ _ C.fn.body _
    have hf : ∀ x n, Fn2NDI.fails ⟨name, front2x cnWz cnQ cnOne2 (tiny2 ((cnRed T nf).enc E nf)) slowName C.fn.body⟩ x n =
        _ := fun x n => front2x_fails cnWz slowName rfl _ (tiny2_nf ((cnRed T nf).enc_nf E nf)) cnQ rfl _ rfl C.fn.body _
    obtain ⟨c1, c2, c3, c4⟩ := C.sound
    have cW : ∀ {x : Binary64} {n : BitVec 64}, CompoundnDom64 x n → cnWz.evalP P0 (.cons n (.cons x .nil)) = true →
        cnW.evalP P0 (.cons n (.cons x .nil)) = true := fun hd h => cnWz_of h hd.2.2.2
    refine ⟨fun x n hd hF => ?_, compoundnEnds_patchZ c2 fun x n => ?_, compoundnEnds_patchZ c3 fun x n => ?_,
      fun x n h1 => ?_⟩
    · rw [hf] at hF
      unfold Fn2NDI.run Exp.eval
      simp only [e]
      split_ifs at hF ⊢ with h1 h
      · exact cnOne2_spec h1.1 h1.2
      · have := tiny2_spec (cW hd h.1) (Red.enc_spec nf (cnRed_ok hT nf) hE hE') h.2
        rwa [cnRed_X hd.2.1] at this
      · exact c1 x n hd hF
    all_goals first
      | rw [hf]; split_ifs
        · rfl
        · rfl
        · exact c4 x n h1
      | unfold Fn2NDI.run Exp.eval
        simp only [e]
        split_ifs with h1 h
        · exact .inr ⟨h1.1, fun hn => by rw [cnOne2_zero hn]⟩
        · by_cases hn : n = 0#64
          · exact absurd ⟨h.1, cnQ_zero hn⟩ h1
          · exact .inr ⟨h.1, fun g => absurd g hn⟩
        · exact .inl rfl

end Mathri.Compoundn.F64
