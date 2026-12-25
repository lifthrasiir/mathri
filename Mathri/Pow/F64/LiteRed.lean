/-
The kernels in plain binary64 (`Mathri.Pow.F64.LiteKer`) behind any reduction `LRed`, a program for
`(y, r, s)`, and the reductions of `pow`, `powr` (`powL`) and `pown` (`pownL`): that of `Mathri.Pow.F64.Dd.ddIn`,
with `s = k + L`, `L` the last word of the row.

`tier12` and `tier25` are the two kernels with their range tests: within `2^12` ulp for `|t| < 1020` if
`|y| < 1536`, else for `|t| < 768`, or `|t| < 600` where the reduction is less accurate (`tier12c`), and within
`2^25` ulp for `|t| < 1020`. `tier12n` and the like are those without FMA, where `r = z·R - 1` stays exact (`rOf`).
-/
module

public import Mathri.Pow.F64.Ma
public import Mathri.Pow.F64.LiteKer
public import Mathri.Pow.F64.LiteTier
public import Mathri.Pow.F64.CR.FastPow
public import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.LitePoly
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Lite

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (p0TabOK tabW)
open Mathri.Pow.F64.Fs (P0 powG' pownG' fsExp)
open Mathri.Pow.F64.Dd (ddIn ddTabOK ddTab4OK ddExpOK ddIn_row ddIn_spec ddTab4_spec one_row tabAt kOf wM1 wK
  zOf rowOf ddIn_z)

set_option exponentiation.threshold 2000

/-! ## The kernels behind a reduction -/

structure LRed (α : Ty) where
  g : Exp [α, .f64] .bool
  red : Exp [α, .f64] (.tup [.f64, .f64, .f64])
  gF : g.hasFail = false
  redF : red.hasFail = false

/-- `y·L` against `X`. -/
def YErr (d w y L X : ℝ) : Prop := |X - y * L| ≤ d + w * |y * L| ∧ (|y| < 1536 → |X - y * L| ≤ d)

theorem YErr.of {d w y L X : ℝ} (w0 : 0 ≤ w) (h : |X - y * L| ≤ d) : YErr d w y L X :=
  ⟨h.trans (le_add_of_nonneg_right (mul_nonneg w0 (abs_nonneg _))), fun _ => h⟩

/-- What the reduction promises for the exponent `X`, with the errors `e`, `c` of the logarithm (`InS`) and `d`
of `y`, or for `|y| ≥ 1536`, where `n` may be rounded, `w` relatively. -/
def LRed.OK {α : Ty} (R : LRed α) (e c d w : ℝ) (X : Binary64 → α.denote → ℝ) : Prop :=
  ∀ (x : Binary64) (a : α.denote), R.g.evalP P0 (.cons a (.cons x .nil)) = true →
    let t := R.red.evalP P0 (.cons a (.cons x .nil))
    ∃ L : ℝ, InS e c L t.2.1 t.2.2.1 ∧ Fin64 t.1 ∧ |val t.1| ≤ 2 ^ 64 ∧ YErr d w (val t.1) L (X x a)

/-- A kernel: its polynomials, its range test, and whether it runs without FMA. -/
structure Tier where
  S : Poly
  A : Lim
  nf : Bool

/-- The program. -/
def LRed.run {α : Ty} (R : LRed α) (E : List (BitVec 64)) (K : Tier) : Exp [α, .f64] (.tup [.f64, .u64]) :=
  .unpack R.red (ltIR K.nf (fsExp E) K.A K.S)

theorem LRed.run_nf {α : Ty} (R : LRed α) (E : List (BitVec 64)) (K : Tier)
    (hK : (ltIR (Γ := [α, .f64]) K.nf (fsExp E) K.A K.S).hasFail = false) : (R.run E K).hasFail = false := by
  change (R.red.hasFail || _) = false
  rw [R.redF, Bool.false_or]; exact hK

/-- What a tier promises, with the errors `e`, `c` and `d` of the reduction. -/
def Tier.OK (K : Tier) (p : ℤ) (e c d w : ℝ) : Prop :=
  (∀ {Γ : List Ty} (E : List (BitVec 64)), (ltIR (Γ := Γ) K.nf (fsExp E) K.A K.S).hasFail = false) ∧
  ∀ {E : List (BitVec 64)}, p0TabOK E = true → ddExpOK E = true → ∀ {L X : ℝ} {y r s : Binary64},
    InS e c L r s → Fin64 y → |val y| ≤ 2 ^ 64 → YErr d w (val y) L X →
      (ltRun K.nf (fsExp E) K.A K.S y r s).2.1 = 0#64 →
      Close64 (ltRun K.nf (fsExp E) K.A K.S y r s).1 ((2 : ℝ) ^ X) p

theorem LRed.run_spec {α : Ty} {R : LRed α} {e c d w : ℝ} {X : Binary64 → α.denote → ℝ}
    (hR : R.OK e c d w X)
    {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true) {K : Tier} {p : ℤ}
    (hK : K.OK p e c d w) {x : Binary64} {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.run E K).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    Close64 ((R.run E K).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) p := by
  obtain ⟨L, H, fy, hy, hX⟩ := hR x a hg
  have e : (R.run E K).evalP P0 (.cons a (.cons x .nil)) = let t := R.red.evalP P0 (.cons a (.cons x .nil))
      ltRun K.nf (fsExp E) K.A K.S t.1 t.2.1 t.2.2.1 :=
    ltIR_eval K.nf (fsExp E) K.A K.S _ _ _ _
  rw [e] at h ⊢
  exact hK.2 hE hE' H fy hy hX h

/-- What `xt` is relatively to `L`, and at most, in units of `2^-53`. -/
noncomputable def xe (nf : Bool) : ℝ := if nf then 161 / 100 / 2 ^ 53 else 0
noncomputable def xc (nf : Bool) : ℝ := if nf then 43 / 10000 / 2 ^ 53 else 0

theorem InS.tot {e c L : ℝ} {r s : Binary64} (nf : Bool) (H : InS e c L r s) :
    |val s + Real.logb 2 (1 + val r) - L| + xt nf (val r) ≤ (e + xe nf) * |L| ∧
      |val s + Real.logb 2 (1 + val r) - L| + xt nf (val r) ≤ 101 / 100 / 2 ^ 53 * |L| + (c + xc nf) := by
  have r0 := abs_nonneg (val r)
  unfold xt xe xc
  split_ifs
  · constructor <;> linarith only [H.err, H.err2, H.hrL, H.hr, r0]
  · rw [add_zero, add_zero, add_zero]; exact ⟨H.err, H.err2⟩

/-- A tier with one bound `a`; `e` is the error of the reduction, `e2` with what the kernel adds. -/
theorem Tier.one_ok {S : Poly} {nf : Bool} {κ ε e e2 c d w Ar : ℝ} {p : ℤ} {a : BitVec 64} (hp : 1 ≤ p) (hp' : p ≤ 30)
    (hnf : ∀ {Γ : List Ty} (E : List (BitVec 64)), (ltIR (Γ := Γ) nf (fsExp E) (.one a) S).hasFail = false)
    (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he1 : e ≤ 1 / 2 ^ 20) (hee : e + xe nf ≤ e2) (he0 : 0 ≤ e2)
    (he : e2 ≤ 1 / 2 ^ 34) (hd : d ≤ 1 / 2 ^ 20) (w0 : 0 ≤ w)
    (w1 : w ≤ 1 / 2 ^ 34)
    (hA0 : 2 ^ 52 ≤ a.toNat) (hA : a.toNat < 0x7ff0000000000000) (hAr : wordAbs a.toNat = Ar) (hA1 : Ar ≤ 1020)
    (hB : Budget p ε (d + 0 + (e2 + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w) * (Ar * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190))
    (hB' : a = 0x408fe00000000000#64 → Budget p ε (d + 0 + (e2 + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w) * (1077 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190)) : Tier.OK ⟨S, .one a, nf⟩ p e c d w :=
  ⟨hnf, fun {E} hE hE' {L X y r s} H fy hy hX h => by
    have hs := (H.tot nf).1.trans (mul_le_mul_of_nonneg_right hee (abs_nonneg _))
    by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
      ((Lim.one a).A y).toNat
    · refine .inl (lt_spec nf hE hE' hS hκ0 hκ he1 he hA0 hA hAr hA1 H hs w0 w1 hX.1 he0 ?_ hB hc)
      have := mul_le_mul_of_nonneg_left hs (abs_nonneg (val y))
      rw [abs_mul]; linarith only [this]
    · refine lt_far nf hE hE' hp hp' hS hκ0 hκ he1 he hd H hs fy hy w0 w1 hX.1 w0 w1 (fun _ => hX.1) he0 (fun _ => ?_) hB' hc h
      have := mul_le_mul_of_nonneg_left hs (abs_nonneg (val y))
      rw [abs_mul]; linarith only [this]⟩

/-- A tier with the bound `b`, `1020` or `1018`, for `|y| < 1536`, else `a`. Only `1020` lets results below the
normal range through. -/
theorem Tier.two_ok {S : Poly} {nf : Bool} {κ ε e e2 c c2 w Ar Br : ℝ} {p : ℤ} {b a : BitVec 64} (hp : 1 ≤ p)
    (hp' : p ≤ 30)
    (hnf : ∀ {Γ : List Ty} (E : List (BitVec 64)), (ltIR (Γ := Γ) nf (fsExp E) (.two b a) S).hasFail = false)
    (hS : S.OK κ ε) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 34) (he1 : e ≤ 1 / 2 ^ 20) (hee : e + xe nf ≤ e2) (he0 : 0 ≤ e2)
    (he : e2 ≤ 1 / 2 ^ 34) (hcc : c + xc nf ≤ c2) (hc0 : 0 ≤ c2) (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2 ^ 34)
    (hA0 : 2 ^ 52 ≤ a.toNat) (hA : a.toNat < 0x7ff0000000000000) (hAr : wordAbs a.toNat = Ar) (hA1 : Ar ≤ 1020)
    (hb : b = 0x408fe00000000000#64 ∧ Br = 1020 ∨ b = 0x408fd00000000000#64 ∧ Br = 1018)
    (hB : Budget p ε (0 + 0 + (e2 + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + w) * (Ar * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190))
    (hB2 : Budget p ε (0 + 1536 * c2 + (101 / 100 / 2 ^ 53 + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + 0) *
      (Br * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) + 1 / 2 ^ 190))
    (hB3 : b = 0x408fe00000000000#64 → Budget p ε (0 + 1536 * c2 +
      (101 / 100 / 2 ^ 53 + 11 / 10 * κ + 305 / 100 / 2 ^ 53 + 0) * (1077 * (1 + 1 / 2 ^ 30) + 1 / 2 ^ 190) +
      1 / 2 ^ 190)) (ha : a ≠ 0x408fe00000000000#64) :
    Tier.OK ⟨S, .two b a, nf⟩ p e c 0 w :=
  ⟨hnf, fun {E} hE hE' {L X y r s} H fy hy hX h => by
    have ht := H.tot nf
    have hs := ht.1.trans (mul_le_mul_of_nonneg_right hee (abs_nonneg _))
    have small : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
        (0x4098000000000000#64).toNat → |val y| < 1536 := fun h2 => by
      have y2 := (Fs.fs_lt (by decide) (by decide) h2).2
      rwa [show wordAbs (0x4098000000000000#64).toNat = 1536 by
        change wordAbs 0x4098000000000000 = 1536; unfold wordAbs; norm_num] at y2
    have eS : (Lim.two b a).A y = 0x408fe00000000000#64 → |val y| < 1536 ∧ b = 0x408fe00000000000#64 := fun eA => by
      by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
          (0x4098000000000000#64).toNat
      · exact ⟨small h2, (ite_eq_left (decide_eq_true h2)).symm.trans eA⟩
      · exact absurd ((ite_eq_right (by rw [decide_eq_true_iff]; exact h2)).symm.trans eA) ha
    have hXs : |val y| < 1536 → |X - val y * L| ≤ 0 + 0 * |val y * L| :=
      fun y2 => (hX.2 y2).trans (by rw [zero_mul, add_zero])
    have eY : |val y| < 1536 → |val y| * (|val s + Real.logb 2 (1 + val r) - L| + xt nf (val r)) ≤
        101 / 100 / 2 ^ 53 * |val y * L| + 1536 * c2 := fun y2 => by
      have a1 := mul_le_mul_of_nonneg_left (ht.2.trans (add_le_add_right hcc _)) (abs_nonneg (val y))
      have a2 := mul_le_mul_of_nonneg_right y2.le hc0
      rw [abs_mul]; linarith only [a1, a2]
    by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (y * ltL nf S r s)) &&& 0x7fffffffffffffff#64).toNat <
      ((Lim.two b a).A y).toNat
    swap
    · exact lt_far nf hE hE' hp hp' hS hκ0 hκ he1 he (by positivity) H hs fy hy w0 w1 hX.1 le_rfl (by positivity)
        (fun eA => hXs (eS eA).1) (by positivity) (fun eA => eY (eS eA).1) (fun eA => hB3 (eS eA).2) hc h
    by_cases h2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat <
      (0x4098000000000000#64).toNat
    · have eA : (Lim.two b a).A y = b := ite_eq_left (decide_eq_true h2)
      have y2 := small h2
      have b1 : 2 ^ 52 ≤ b.toNat ∧ b.toNat < 0x7ff0000000000000 ∧ wordAbs b.toNat = Br ∧ Br ≤ 1020 := by
        rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by decide, by decide, by change wordAbs 0x408fe00000000000 = 1020; unfold wordAbs; norm_num, le_rfl⟩
        · exact ⟨by decide, by decide, by change wordAbs 0x408fd00000000000 = 1018; unfold wordAbs; norm_num,
            by norm_num⟩
      exact .inl (lt_spec nf hE hE' hS hκ0 hκ he1 he (by rw [eA]; exact b1.1) (by rw [eA]; exact b1.2.1)
        (by rw [eA]; exact b1.2.2.1) b1.2.2.2 H hs le_rfl (by positivity) (hXs y2) (by positivity) (eY y2) hB2 hc)
    · have eA : (Lim.two b a).A y = a := ite_eq_right (by rw [decide_eq_true_iff]; exact h2)
      refine .inl (lt_spec nf hE hE' hS hκ0 hκ he1 he (by rw [eA]; exact hA0) (by rw [eA]; exact hA)
        (by rw [eA]; exact hAr) hA1 H hs w0 w1 hX.1 he0 ?_ hB hc)
      have := mul_le_mul_of_nonneg_left hs (abs_nonneg (val y))
      rw [abs_mul]; linarith only [this]⟩

/-- `1020` with `768`, `768`, `1020` with `600`, and `1020`. -/
def tier12 : Tier := ⟨p12, .two 0x408fe00000000000#64 0x4088000000000000#64, false⟩
def tier12r : Tier := ⟨p12, .one 0x4088000000000000#64, false⟩
def tier12c : Tier := ⟨p12, .two 0x408fe00000000000#64 0x4082c00000000000#64, false⟩
def tier25 : Tier := ⟨p25, .one 0x408fe00000000000#64, false⟩

private theorem xe_f : xe false = 0 := rfl
private theorem xc_f : xc false = 0 := rfl

theorem tier12_ok : tier12.OK 12 (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) 0 0 :=
  Tier.two_ok (Ar := 768) (Br := 1020) (e2 := 26 / 10 / 2 ^ 53) (c2 := 53 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    (fun _ => rfl) p12_ok (by positivity) (by norm_num) (by norm_num) (by rw [xe_f, add_zero]) (by positivity)
    (by norm_num) (by rw [xc_f, add_zero]) (by positivity) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x4088000000000000 = 768; unfold wordAbs; norm_num) (by norm_num) (.inl ⟨rfl, rfl⟩)
    (by unfold Budget; norm_num) (by unfold Budget; norm_num) (fun _ => by unfold Budget; norm_num) (by decide)

/-- For `rootn`, whose `t` stays below. -/
theorem tier12r_ok {c : ℝ} : tier12r.OK 12 (26 / 10 / 2 ^ 53) c (520 / 2 ^ 53) 0 :=
  Tier.one_ok (Ar := 768) (e2 := 26 / 10 / 2 ^ 53) (by norm_num) (by norm_num) (fun _ => rfl) p12_ok (by positivity)
    (by norm_num) (by norm_num) (by rw [xe_f, add_zero]) (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x4088000000000000 = 768; unfold wordAbs; norm_num) (by norm_num)
    (by unfold Budget; norm_num) (fun h => absurd h (by decide))

theorem tier12c_ok : tier12c.OK 12 (43 / 10 / 2 ^ 53) (54 / 100 / 2 ^ 53) 0 (102 / 100 / 2 ^ 53) :=
  Tier.two_ok (Ar := 600) (Br := 1020) (e2 := 43 / 10 / 2 ^ 53) (c2 := 54 / 100 / 2 ^ 53) (by norm_num) (by norm_num)
    (fun _ => rfl) p12_ok (by positivity) (by norm_num) (by norm_num) (by rw [xe_f, add_zero]) (by positivity)
    (by norm_num) (by rw [xc_f, add_zero]) (by positivity) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x4082c00000000000 = 600; unfold wordAbs; norm_num) (by norm_num) (.inl ⟨rfl, rfl⟩)
    (by unfold Budget; norm_num) (by unfold Budget; norm_num) (fun _ => by unfold Budget; norm_num) (by decide)

/-- `e` is that of a reduction which leaves out a part of `2^-53`. -/
theorem tier25_ok {c : ℝ} : tier25.OK 25 (1 / 2 ^ 43) c (520 / 2 ^ 53) (102 / 100 / 2 ^ 53) :=
  Tier.one_ok (Ar := 1020) (e2 := 1 / 2 ^ 43) (by norm_num) (by norm_num) (fun _ => rfl) p25_ok (by positivity)
    (by norm_num) (by norm_num) (by rw [xe_f, add_zero]) (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x408fe00000000000 = 1020; unfold wordAbs; norm_num) (by norm_num)
    (by unfold Budget; norm_num) (fun _ => by unfold Budget; norm_num)

/-! Without FMA the kernel adds `xe`, so the bounds are `1020` with `700`, `640`, and `1018` with `512`. -/

def tier12n : Tier := ⟨p12n, .two 0x408fe00000000000#64 0x4085e00000000000#64, true⟩
def tier12rn : Tier := ⟨p12n, .one 0x4084000000000000#64, true⟩
def tier12cn : Tier := ⟨p12n, .two 0x408fd00000000000#64 0x4080000000000000#64, true⟩
def tier25n : Tier := ⟨p25n, .one 0x408fe00000000000#64, true⟩

private theorem xe_t : xe true = 161 / 100 / 2 ^ 53 := rfl
private theorem xc_t : xc true = 43 / 10000 / 2 ^ 53 := rfl

theorem tier12n_ok : tier12n.OK 12 (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) 0 0 :=
  Tier.two_ok (Ar := 700) (Br := 1020) (e2 := 421 / 100 / 2 ^ 53) (c2 := 5343 / 10000 / 2 ^ 53) (by norm_num)
    (by norm_num) (fun _ => rfl) p12n_ok (by positivity) (by norm_num) (by norm_num) (by rw [xe_t]; norm_num)
    (by positivity) (by norm_num) (by rw [xc_t]; norm_num) (by positivity) (by positivity) (by norm_num) (by decide)
    (by decide) (by change wordAbs 0x4085e00000000000 = 700; unfold wordAbs; norm_num) (by norm_num)
    (.inl ⟨rfl, rfl⟩) (by unfold Budget; norm_num) (by unfold Budget; norm_num) (fun _ => by unfold Budget; norm_num)
    (by decide)

theorem tier12rn_ok {c : ℝ} : tier12rn.OK 12 (26 / 10 / 2 ^ 53) c (520 / 2 ^ 53) 0 :=
  Tier.one_ok (Ar := 640) (e2 := 421 / 100 / 2 ^ 53) (by norm_num) (by norm_num) (fun _ => rfl) p12n_ok
    (by positivity) (by norm_num) (by norm_num) (by rw [xe_t]; norm_num) (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x4084000000000000 = 640; unfold wordAbs; norm_num) (by norm_num)
    (by unfold Budget; norm_num) (fun h => absurd h (by decide))

theorem tier12cn_ok : tier12cn.OK 12 (43 / 10 / 2 ^ 53) (54 / 100 / 2 ^ 53) 0 (102 / 100 / 2 ^ 53) :=
  Tier.two_ok (Ar := 512) (Br := 1018) (e2 := 591 / 100 / 2 ^ 53) (c2 := 5443 / 10000 / 2 ^ 53) (by norm_num)
    (by norm_num) (fun _ => rfl) p12n_ok (by positivity) (by norm_num) (by norm_num) (by rw [xe_t]; norm_num)
    (by positivity) (by norm_num) (by rw [xc_t]; norm_num) (by positivity) (by positivity) (by norm_num) (by decide)
    (by decide) (by change wordAbs 0x4080000000000000 = 512; unfold wordAbs; norm_num) (by norm_num)
    (.inr ⟨rfl, rfl⟩) (by unfold Budget; norm_num) (by unfold Budget; norm_num) (fun h => absurd h (by decide))
    (by decide)

theorem tier25n_ok {c : ℝ} : tier25n.OK 25 (1 / 2 ^ 43) c (520 / 2 ^ 53) (102 / 100 / 2 ^ 53) :=
  Tier.one_ok (Ar := 1020) (e2 := 2 / 2 ^ 43) (by norm_num) (by norm_num) (fun _ => rfl) p25n_ok (by positivity)
    (by norm_num) (by norm_num) (by rw [xe_t]; norm_num) (by positivity)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by decide) (by decide)
    (by change wordAbs 0x408fe00000000000 = 1020; unfold wordAbs; norm_num) (by norm_num)
    (by unfold Budget; norm_num) (fun _ => by unfold Budget; norm_num)

theorem InS.mono {e e' c L : ℝ} {r s : Binary64} (H : InS e c L r s) (h : e ≤ e') : InS e' c L r s :=
  ⟨H.fr, H.fs, H.hr, H.hrL, H.hL0, H.hL, H.err.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)), H.err2⟩

/-! ## The logarithm's argument -/

/-- `s = k + L`. -/
def sOf (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  kOf x + tabAt T ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 44) &&& 255#64) <<< 2 + 3#64)

/-- `|log2(1 + r)| ≥ |r|`. -/
theorem log_lower {r : ℝ} (hr : |r| ≤ 3 / 1024) : |r| ≤ |Real.logb 2 (1 + r)| := by
  have h := lQ12_spec hr
  have hq : |lQ12 r| ≤ 3 / 4 := by
    obtain ⟨a, b⟩ := abs_le.1 hr
    have h1 : |r * (-1082900258554397 / 4503599627370496)| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_neg (by norm_num : (-1082900258554397 / 4503599627370496 : ℝ) < 0)]
      linarith only [hr]
    have h2 := pm hr ((abs_add_le _ _).trans (add_le_add_right h1 |(1299475261931137 / 4503599627370496 : ℝ)|))
    have h3 := pm hr ((abs_add_le _ _).trans (add_le_add_right h2 |(-6497320848299737 / 18014398509481984 : ℝ)|))
    have h4 := pm hr ((abs_add_le _ _).trans (add_le_add_right h3 |(4331547232312285 / 9007199254740992 : ℝ)|))
    unfold lQ12
    refine (abs_add_le _ _).trans ((add_le_add_right h4 _).trans ?_)
    norm_num [abs_of_pos, abs_of_neg]
  have h2 : |r ^ 2 * lQ12 r| ≤ 3 / 1024 * |r| * (3 / 4) := by
    refine pm ?_ hq
    rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have a := abs_sub_abs_le_abs_sub (r * (3248660424278399 / 2251799813685248)) (Real.logb 2 (1 + r))
  have b := abs_sub (r * (3248660424278399 / 2251799813685248) + r ^ 2 * lQ12 r - Real.logb 2 (1 + r))
    (r ^ 2 * lQ12 r)
  rw [show r * (3248660424278399 / 2251799813685248) + r ^ 2 * lQ12 r - Real.logb 2 (1 + r) - r ^ 2 * lQ12 r =
    r * (3248660424278399 / 2251799813685248) - Real.logb 2 (1 + r) by ring] at b
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 2251799813685248)] at a
  linarith only [a, b, h, h2, abs_nonneg r]

/-- The error of `s`, over the reals: `k` is an integer, `A` the logarithm of the row, `F` its rounding,
`s` that of `k + F`. -/
theorem s_err {k : ℤ} {A F s ℓ L : ℝ} (hA : |A| ≤ 5201 / 10000) (hF : |F - A| ≤ 1 / 2 ^ 53 * |A|)
    (hs : |s - (k + F)| ≤ 1 / 9007199254740992 * |k + F| + 1 / 2 ^ 200) (hs0 : k = 0 → s = F)
    (hℓ : |ℓ| ≤ 425 / 100000) (hL : |k + A + ℓ - L| ≤ 1 / 2 ^ 94) (hL0 : 139 / 51200 ≤ |L|) :
    |s + ℓ - L| ≤ 26 / 10 / 2 ^ 53 * |L| ∧ |s + ℓ - L| ≤ 101 / 100 / 2 ^ 53 * |L| + 53 / 100 / 2 ^ 53 := by
  have a1 := abs_add_le (k + A + ℓ - L) (L - ℓ)
  rw [show k + A + ℓ - L + (L - ℓ) = k + A by ring] at a1
  have a2 := abs_sub L ℓ
  by_cases hk : k = 0
  · rw [hs0 hk]
    rw [hk, Int.cast_zero, zero_add] at hL a1
    have t := abs_add_le (F - A) (A + ℓ - L)
    rw [show F - A + (A + ℓ - L) = F + ℓ - L by ring] at t
    constructor <;> linarith only [t, hF, hL, a1, a2, hℓ, hL0]
  · have k1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have b1 := abs_sub (k + A : ℝ) A
    rw [add_sub_cancel_right] at b1
    have b2 := abs_add_le (k + A : ℝ) (F - A)
    rw [show (k : ℝ) + A + (F - A) = k + F by ring] at b2
    have t := abs_add_le (s - (k + F)) ((F - A) + (k + A + ℓ - L))
    have t2 := abs_add_le (F - A) (k + A + ℓ - L)
    rw [show s - (k + F) + ((F - A) + (k + A + ℓ - L)) = s + ℓ - L by ring] at t
    constructor <;> linarith only [t, t2, hs, hF, hL, a1, a2, b1, b2, k1, hA, hℓ, hL0]

/-- Around `1`, `s = 0`. -/
theorem sOf_zero {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) {x : Binary64}
    (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (s0 : val (ddIn T x).2.1 = 0)
    (l0 : val (ddIn T x).2.2 = 0) : Fin64 (sOf T x) ∧ val (sOf T x) = 0 := by
  obtain ⟨q, j, hq, hj, -, -, -, H, z, -, -, -, -, -, -, -, -, -, vs, el, e3, fk, vk⟩ := ddIn_row hT fx h
  obtain ⟨fF, hF, -⟩ := ddTab4_spec h4 hj
  rw [vs] at s0
  have hl : |val (tabW T (4 * j + 1))| < 1 := by
    rcases H.row with ⟨-, g, -⟩ | ⟨-, -, g, -⟩
    · rw [g, abs_zero]; norm_num
    · linarith only [g]
  have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| < 1 := by
    rw [show (((q : ℤ) - 1024 : ℤ) : ℝ) = -val (tabW T (4 * j + 1)) by linarith only [s0], abs_neg]
    exact hl
  rw [← Int.cast_abs] at hk
  have hk := Int.abs_lt_one_iff.1 (by exact_mod_cast hk : |(q : ℤ) - 1024| < 1)
  rw [hk, Int.cast_zero, zero_add] at s0
  rw [hk, Int.cast_zero] at vk
  rw [el] at l0
  rw [s0, l0, add_zero, abs_zero, mul_zero, sub_zero] at hF
  have F0 := abs_nonpos_iff.1 hF
  unfold sOf
  rw [e3]
  have f := add_fin fk fF (by rw [vk, F0, add_zero, abs_zero]; positivity)
  exact ⟨f, by rw [add_val f, vk, F0, add_zero]; exact roundAt_of_onGrid onGrid_zero⟩

/-- **The argument of the logarithm.** -/
theorem inS_of {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) {x : Binary64}
    (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (hX : Real.logb 2 (val x) ≠ 0) :
    InS (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) (Real.logb 2 (val x)) (ddIn T x).1 (sOf T x) ∧
      |val (ddIn T x).1| ≤ 29 / 10000 := by
  have I := ddIn_spec hT fx h
  have J := Fs.inL_of_in hX I
  obtain ⟨q, j, hq, hj, -, -, -, H, z, z0, z1, z2, hz, fr, vr, br, -, fs, vs, el, e3, fk, vk⟩ :=
    ddIn_row hT fx h
  obtain ⟨fF, hF, hr4⟩ := ddTab4_spec h4 hj
  have hℓ := Mathri.Real.abs_logb2_one_add_le (br.trans (by norm_num))
  have hA : |val (tabW T (4 * j + 1)) + val (tabW T (4 * j + 2))| ≤ 5201 / 10000 := by
    have a := abs_add_le (val (tabW T (4 * j + 1))) (val (tabW T (4 * j + 2)))
    rcases H.row with ⟨-, a1, a2⟩ | ⟨-, -, a1, a2, -⟩
    · rw [a1, a2]; norm_num
    · linarith only [a, a1, a2]
  have hk : |((((q : ℤ) - 1024 : ℤ)) : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  unfold sOf
  rw [e3]
  obtain ⟨f, e, -⟩ := rn_add (A := 1024) (B := 2) fk fF (by rw [vk]; exact hk)
    (by have := abs_le_of_sub hF; linarith only [this, hA]) (by norm_num)
  have e := weaken_η e
  rw [vk] at e
  have e0 : ((q : ℤ) - 1024 : ℤ) = 0 → val (kOf x + tabW T (4 * j + 3)) = val (tabW T (4 * j + 3)) := fun h => by
    rw [add_val f, vk, h, Int.cast_zero, zero_add]; exact roundAt_of_onGrid (onGrid_val fF)
  have r29 : |val (ddIn T x).1| ≤ 29 / 10000 := by rw [vr]; exact hr4 z z1 z2
  refine ⟨?_, r29⟩
  rcases I.cs with ⟨s0, l0, eL⟩ | ⟨-, b1, b2, b3, b4, b5⟩
  · -- around `1`
    have rne : val (ddIn T x).1 ≠ 0 := fun h => hX (by rw [eL, h, add_zero, Real.logb_one])
    have rg := J.r0.resolve_left rne
    have lo := log_lower br
    rw [← eL] at lo
    refine ⟨fr, f, br, by linarith only [lo, abs_nonneg (Real.logb 2 (val x))],
      by linarith only [lo, rg], by rw [eL]; linarith only [hℓ, br], ?_, ?_⟩ <;>
    · have z := (sOf_zero hT h4 fx h s0 l0).2
      unfold sOf at z
      rw [e3] at z
      rw [z, zero_add, ← eL, sub_self, abs_zero]; positivity
  · have se := s_err (ℓ := Real.logb 2 (1 + val (ddIn T x).1)) (L := Real.logb 2 (val x)) hA hF e e0 (by linarith only [hℓ, r29]) (by
      rw [vs, el, add_assoc (((q : ℤ) - 1024 : ℤ) : ℝ)] at b4
      exact b4) b5
    refine ⟨fr, f, br, by linarith only [br, b5], by linarith only [b5], ?_, se.1, se.2⟩
    · have t := abs_sub (val (ddIn T x).2.1 + val (ddIn T x).2.2 + Real.logb 2 (1 + val (ddIn T x).1))
        (val (ddIn T x).2.1 + val (ddIn T x).2.2 + Real.logb 2 (1 + val (ddIn T x).1) - Real.logb 2 (val x))
      rw [sub_sub_cancel] at t
      have t1 := abs_add_le (val (ddIn T x).2.1 + val (ddIn T x).2.2) (Real.logb 2 (1 + val (ddIn T x).1))
      have t2 := abs_add_le (val (ddIn T x).2.1) (val (ddIn T x).2.2)
      linarith only [t, t1, t2, b2, b3, b4, hℓ, br]

/-! ## `pow` and `pown` -/

/-- `r = z·R - 1`, exact with FMA or without. -/
def rOf (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 := spR nf (zOf x) (rowOf T x) (d64 wM1)

theorem rOf_val (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) {x : Binary64} (fx : Fin64 x)
    (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) : Fin64 (rOf nf T x) ∧ val (rOf nf T x) = val (ddIn T x).1 := by
  obtain ⟨fz, fR, z1, z2, hw, hg, N, vR, hN⟩ := ddIn_z hT fx h
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have az : |val (zOf x)| = val (zOf x) := abs_of_pos (by linarith only [z1])
  have e : (ddIn T x).1 = ExecFloat.Binary.fma (zOf x) (rowOf T x) (d64 wM1) := rfl
  have er : val (zOf x) * val (rowOf T x) + val (d64 wM1) = val (zOf x) * val (rowOf T x) - 1 := by rw [fM.2]; ring
  rw [← er] at hg
  obtain ⟨f, v⟩ := spR_val nf fz fR fM.1 (by rw [az]; exact le_trans (by norm_num) z1)
    (by rw [az]; linarith only [z2]) vR hN (C := -1) (by rw [fM.2]; norm_num)
    (.inr ⟨by norm_num, by rw [az]; linarith only [z1]⟩) hg
  have f2 := fma_fin fz fR fM.1 (by rw [er]; exact hw.trans (by norm_num))
  exact ⟨f, by rw [e, fma_exact f2 hg]; exact v⟩

theorem InS.congr {e c L : ℝ} {r r' s : Binary64} (H : InS e c L r s) (f : Fin64 r') (v : val r' = val r) :
    InS e c L r' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  rw [← v] at h3 h4 h7 h8
  exact ⟨f, h2, h3, h4, h5, h6, h7, h8⟩

/-- The program for `r` on `[i, u, ix, …]`. -/
def rIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: .u64 :: .u64 :: Γ) .f64 := match nf with
  | false => .fma64 (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table T (.trunc (v# 0)))) (.f64 wM1)
  | true => .let_ (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
    (.let_ (.ofBits64 (.table T (.trunc (v# 1)))) (spRIR true (.succ .zero) .zero (.f64 wM1)))

/-- `(r, s)` on `[x, …]`, then `k` on `[s, r, i, u, ix, x, …]`. -/
def ltInIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t) : Exp (.f64 :: Γ) t :=
  .let_ (.bits64 (v# 0))
  (.let_ (.iadd (v# 0) (.word wAdd))
  (.let_ (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
  (.let_ (rIR nf T)
  (.let_ (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 2) 52))) (.f64 wK))
      (.ofBits64 (.table T (.trunc (.iadd (v# 1) (.word 3#64))))))
    k))))

theorem ltInIR_eval (nf : Bool) (T : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} {t : Ty}
    {k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .f64 :: Γ) t} (x : Binary64) (ρ : Env Γ)
    {f : Binary64 → Binary64 → t.denote}
    (hk : ∀ s r i u ix, k.evalP pool (.cons s (.cons r (.cons i (.cons u (.cons ix (.cons x ρ)))))) = f r s) :
    (ltInIR nf T k).evalP pool (.cons x ρ) = f (rOf nf T x) (sOf T x) := by
  cases nf <;>
  · simp only [ltInIR, Exp.evalP, Env.get, hk]
    rfl

theorem inS_r (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) {x : Binary64}
    (fx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x) (hX : Real.logb 2 (val x) ≠ 0) :
    InS (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) (Real.logb 2 (val x)) (rOf nf T x) (sOf T x) :=
  have r := rOf_val nf hT fx h
  (inS_of hT h4 fx h hX).1.congr r.1 r.2

def powL (nf : Bool) (T : List (BitVec 64)) : LRed .f64 where
  g := powG'
  red := .let_ (v# 1) (ltInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
  gF := rfl
  redF := by cases nf <;> rfl

def pownL (nf : Bool) (T : List (BitVec 64)) : LRed .u64 where
  g := pownG'
  red := .let_ (.cvt64 (v# 0)) (.let_ (v# 2) (ltInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  gF := rfl
  redF := by cases nf <;> rfl

theorem powL_ok (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) :
    (powL nf T).OK (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) 0 0 fun x y => val y * Real.logb 2 (val x) := by
  intro x y h
  obtain ⟨fx, hlo, hX⟩ := Fs.powG'_norm h
  unfold powL
  simp only [Exp.evalP, Env.get]
  rw [ltInIR_eval nf T x _ (f := fun r s => (y, r, s, ())) (fun _ _ _ _ _ => rfl)]
  have y2 : |val y| ≤ 2 ^ 64 := by
    obtain ⟨-, -, -, -, y2, -⟩ := Fs.powRed_ok hT x y h
    exact y2
  refine ⟨_, inS_r nf hT h4 fx hlo hX, (Fs.powG'_dom h).2.2.2.1, y2, .of le_rfl ?_⟩
  rw [sub_self, abs_zero]

theorem pownL_ok (nf : Bool) {T : List (BitVec 64)} (hT : ddTabOK T = true) (h4 : ddTab4OK T = true) :
    (pownL nf T).OK (26 / 10 / 2 ^ 53) (53 / 100 / 2 ^ 53) 0 0 fun x n => n.toInt * Real.logb 2 (val x) := by
  intro x n h
  obtain ⟨fy, hX, -, -, y2, vy⟩ := Fs.pownG'_red hT h
  obtain ⟨fx, hlo⟩ := Fs.pownG'_norm h
  unfold pownL
  simp only [Exp.evalP, Env.get]
  rw [ltInIR_eval nf T x _ (f := fun r s => (cvt64F n, r, s, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨_, inS_r nf hT h4 fx hlo hX, fy, y2.trans (by norm_num), .of le_rfl ?_⟩
  rw [vy, sub_self, abs_zero]

theorem LRed.OK.mono {α : Ty} {R : LRed α} {e e' c d d' w w' : ℝ} {X : Binary64 → α.denote → ℝ} (h : R.OK e c d w X)
    (he : e ≤ e') (hd : d ≤ d') (hw : w ≤ w') : R.OK e' c d' w' X := fun x a hg => by
  obtain ⟨L, H, fy, hy, hX⟩ := h x a hg; exact ⟨L, H.mono he, fy, hy,
    hX.1.trans (add_le_add hd (mul_le_mul_of_nonneg_right hw (abs_nonneg _))), fun g => (hX.2 g).trans hd⟩

end Mathri.Pow.F64.Lite
