/-
The short kernels of `powf_p0`, `powf_p7` and `powf_p14` in any rounding mode `m` (`Tier`): the logarithms and the
exponentials of `Mathri.Pow.F32.Fast.t0`, `t7` and `t14`, here for `p14`,

    g = fma(w², Q(w), fma(w, C1, kt)) ≈ log2 x,  t = y·g
    v = t + 1.5·2^44, r = t - (v - 1.5·2^44)     |r| ≤ 1/256 in every mode
    2^t ≈ T + T·(r·c)                            T = 2^(k/256) from the table of `exp2_p0`

Adding `1.5·2^44` rounds `t` to a multiple of `1/256` next to it on the side of the mode, so a table twice as fine as
that of round-to-nearest keeps `r` as small, and the same `c` serves. The result is `2^t` rounded to binary32 in the
mode where `-150 < t < 128 - 7·10^-6`, and `0` or `∞` beyond, by one select (`endV_spec`). `p0` is rounded to 24 bits
to nearest before that (`n24`), and its select is at `128`.
-/
module

public import Mathri.Pow.F32.AnyMode.Clamp
public import Mathri.Pow.F32.AnyMode.Near24
public import Mathri.Pow.F32.ShortKer
public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Exp2.F64.P1.Fn
import Mathri.Pow.F64.CR.FastKer
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F32.FastTier
import Mathri.Pow.F32.FastCore
import Mathri.Pow.F32.AnyMode.Poly
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Interval
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F32.Any.Lite

open Mathri.Exp2 (wSH44)
open Mathri.IR Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (fsT fsExp)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- `11` and the slope of the exponential. -/
def wMid : Nat := 0x4026000000000000
def wSl : Nat := 0x3fe62e44c5aad24c
/-- `139 - 7.0035·10^-6`. -/
def wHalf : BitVec 64 := 0x40615ffff1500000#64

/-- The table of the exponential. -/
def eTab : List (BitVec 64) := fsExp Mathri.Exp2.F64.P0.Data.T256

/-- The accuracy: the polynomials and the ending. -/
inductive Tier
  | p0 | p7 | p14

/-- Where the result is `0` or `∞`, on `|t + 11|`. -/
def Tier.half : Tier → BitVec 64
  | .p0 => 0x4061600000000000#64
  | _ => wHalf

/-- `Q(w)` on `w` and `w²`. -/
def qIR (d : Tier) {Γ : List Ty} (w w2 : Exp Γ .f64) : Exp Γ .f64 :=
  match d with
  | .p0 => .fma64 w2 (.f64 0xbfd7155d1ecd87f6) (.fma64 w (.f64 0x3fdec719289c9c15) (.f64 0xbfe71547652857f5))
  | .p7 => .fma64 w (.f64 0x3fdec71c53b385b2) (.f64 0xbfe715500c041b5b)
  | .p14 => .f64 0xbfe71552efd6e75c

/-- `(2^r - 1)/r`. -/
def pIR (d : Tier) {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ .f64 :=
  match d with
  | .p0 => .fma64 r (.f64 0x3fcebfbf3aad8196) (.f64 0x3fe62e4453f4d230)
  | _ => .f64 wSl

/-- The conversion to binary32. -/
def rIR (d : Tier) {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ .f32 :=
  match d with
  | .p0 => .note (.rem "To nearest on the word first, whatever the mode: the conversion alone could be an ulp off") <|
      .rnd (.ofBits64 (.and (.iadd (.bits64 e) (.word 0x10000000#64)) (.word 0xffffffffe0000000#64)))
  | _ => .rnd e

/-- On `[t, …]`: `2^t` rounded to binary32. -/
def endIR (d : Tier) {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .note (.rem "2^t = T*(1 + r*P(r)): T from the table, r the rest of t, v being t rounded to a multiple of 2^-8") <|
  .let_ "v" (.add64 (v# 0) (.f64 wSH44))
  (.let_ "n" (.bits64 (v# 0))
  (.let_ "r" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wSH44)))
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44)
    (.table "powE" eTab (.trunc (.shl (.and (v# 1) (.word 255#64)) 1)))))
  (.let_ "E" (.fma64 (v# 0) (.mul64 (v# 1) (pIR d (v# 1))) (v# 0))
  (.note (.rem "0 or +inf unless t is between -150 and 128") <|
  .let_ "far" (.ofBits64 (.ite (.lt64 (v# 5) (.f64 0)) (.word 0#64) (.word 0x7ff0000000000000#64)))
  (.let_ "at" (.and (.bits64 (.add64 (v# 6) (.f64 wMid))) (.word 0x7fffffffffffffff#64))
  (rIR d (.ite (.ult (v# 0) (.word d.half)) (v# 2) (v# 1)))))))))

/-! ## The values -/

def qV (d : Tier) (m : Mode) (w : Binary64) : Binary64 :=
  match d with
  | .p0 => fma64M m (mul64M m w w) (d64 0xbfd7155d1ecd87f6)
      (fma64M m w (d64 0x3fdec719289c9c15) (d64 0xbfe71547652857f5))
  | .p7 => fma64M m w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)
  | .p14 => d64 0xbfe71552efd6e75c

def pV (d : Tier) (m : Mode) (r : Binary64) : Binary64 :=
  match d with
  | .p0 => fma64M m r (d64 0x3fcebfbf3aad8196) (d64 0x3fe62e4453f4d230)
  | _ => d64 wSl

def rV (d : Tier) (m : Mode) (e : Binary64) : Binary32 :=
  match d with
  | .p0 => rndM m (n24 e)
  | _ => rndM m e

/-- `log2 x` from `w` and `kt`. -/
def gV (d : Tier) (m : Mode) (w kt : Binary64) : Binary64 :=
  fma64M m (mul64M m w w) (qV d m w) (fma64M m w (d64 wC1) kt)

/-- `2^t`. -/
def expV (d : Tier) (m : Mode) (t : Binary64) : Binary64 :=
  let v := add64M m t (d64 wSH44)
  let T := fsT eTab v
  let r := sub64M m t (sub64M m v (d64 wSH44))
  fma64M m T (mul64M m r (pV d m r)) T

/-- The word of `|t + 11|`. -/
def atW (m : Mode) (t : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m t (f64w wMid))) &&& 0x7fffffffffffffff#64

def endV (d : Tier) (m : Mode) (t : Binary64) : Binary32 :=
  rV d m (if (atW m t).toNat < d.half.toNat then expV d m t else
    ExecFloat.Binary.ofNatBits (if t < f64w 0 then 0#64 else 0x7ff0000000000000#64).toNat)

theorem qIR_evalM (d : Tier) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (w w2 : Exp Γ .f64) (ρ : Env Γ)
    (h : w2.evalM m pool ρ = mul64M m (w.evalM m pool ρ) (w.evalM m pool ρ)) :
    (qIR d w w2).evalM m pool ρ = qV d m (w.evalM m pool ρ) := by
  cases d
  · unfold qIR qV
    simp only [Exp.evalM, h]
  · rfl
  · rfl

theorem pIR_evalM (d : Tier) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (pIR d r).evalM m pool ρ = pV d m (r.evalM m pool ρ) := by cases d <;> rfl

theorem rIR_evalM (d : Tier) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ) :
    (rIR d e).evalM m pool ρ = rV d m (e.evalM m pool ρ) := by cases d <;> rfl

theorem endIR_evalM (d : Tier) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (endIR d).evalM m pool (.cons t ρ) = endV d m t := by
  unfold endIR endV expV atW fsT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, pIR_evalM, rIR_evalM]

/-! ## The reduction -/

/-- The reduction on the binary32 word gives the values of `fkInIR`. -/
theorem fkInSIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u32 :: Γ) τ) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (ρ : Env Γ) :
    (Short.fkInSIR T k).evalM m pool (.cons (wordOf x) ρ) = k.evalM m pool (.cons (ktM m T x)
      (.cons (wM false m T x) (.cons (jF x) (.cons (wordOf x + 0x00ccaaaa#32) (.cons (wordOf x) ρ))))) := by
  obtain ⟨fz, ez⟩ := Short.z32_ext h1 h2
  have e : extM m (Short.z32 (wordOf x)) = zF x := (extM_eq m fz).trans ez
  unfold Short.z32 ofW32 at e
  simp only [Short.fkInSIR, Exp.evalM, Env.get, maIR_evalM]
  unfold wM
  rw [← e]
  rfl

/-! ## The logarithm -/

/-- The error of `gV`. -/
noncomputable def κg : Tier → ℝ
  | .p0 => 14 / 10 ^ 12
  | .p7 => 62 / 10 ^ 10
  | .p14 => 826 / 10 ^ 8

/-- The error of the polynomial. -/
noncomputable def κq : Tier → ℝ
  | .p0 => 118 / 10 ^ 13
  | .p7 => 5601 / 10 ^ 12
  | .p14 => 75 / 10 ^ 7

private theorem qV_near (d : Tier) (m : Mode) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    Fin64 (qV d m w) ∧ |val (qV d m w) - val (qV d .nearest w)| ≤ 1 / 2 ^ 48 := by
  cases d
  · obtain ⟨fa, va⟩ := dec (w := 0x3fdec719289c9c15) (q := 8663160170781717 / 18014398509481984) (by decide +kernel)
    obtain ⟨fb, vb⟩ := dec (w := 0xbfe71547652857f5) (q := -6497320848349173 / 9007199254740992) (by decide +kernel)
    obtain ⟨fc, vc⟩ := dec (w := 0xbfd7155d1ecd87f6) (q := -3248707078636539 / 9007199254740992) (by decide +kernel)
    have A : |val (d64 0x3fdec719289c9c15)| ≤ 1 := by rw [va, abs_of_pos (by norm_num)]; norm_num
    have B : |val (d64 0xbfe71547652857f5)| ≤ 1 := by rw [vb, abs_of_neg (by norm_num)]; norm_num
    have C : |val (d64 0xbfd7155d1ecd87f6)| ≤ 1 := by rw [vc, abs_of_neg (by norm_num)]; norm_num
    have key : ∀ n : Mode, Fin64 (qV .p0 n w) ∧ |val (qV .p0 n w) - (val w * val w * val (d64 0xbfd7155d1ecd87f6) +
        (val w * val (d64 0x3fdec719289c9c15) + val (d64 0xbfe71547652857f5)))| ≤ 1 / 2 ^ 49 := by
      intro n
      have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
      have e9 := eta_small
      obtain ⟨fs, es, -⟩ := rm_mul n fw fw hw hw (by norm_num)
      change Fin64 (mul64M n w w) at fs
      change |val (mul64M n w w) - val w * val w| ≤ _ at es
      have w2 : |val w * val w| ≤ 1 / 256 * (1 / 256) := by
        rw [abs_mul]; exact mul_le_mul hw hw (abs_nonneg _) (by norm_num)
      obtain ⟨fi, ei⟩ := maM_spec false n fw fa fb hw A B (by norm_num)
      have p : |val w * val (d64 0x3fdec719289c9c15)| ≤ 1 / 256 * 1 := by
        rw [abs_mul]; exact mul_le_mul hw A (abs_nonneg _) (by norm_num)
      have s := abs_add_le (val w * val (d64 0x3fdec719289c9c15)) (val (d64 0xbfe71547652857f5))
      change Fin64 (maM false n (mul64M n w w) _ (maM false n w _ _)) ∧
        |val (maM false n (mul64M n w w) _ (maM false n w _ _)) - _| ≤ _
      generalize maM false n w (d64 0x3fdec719289c9c15) (d64 0xbfe71547652857f5) = i at *
      generalize mul64M n w w = q at *
      rw [hu] at es ei
      have qb : |val q| ≤ 1 / 100 := by
        have := abs_le_of_sub es
        linarith only [this, w2, e9]
      have ib : |val i| ≤ 2 := by
        have := abs_le_of_sub ei
        linarith only [this, p, s, B, e9]
      obtain ⟨f, e⟩ := maM_spec false n fs fc fi qb C ib (by norm_num)
      refine ⟨f, ?_⟩
      have qc : |val q * val (d64 0xbfd7155d1ecd87f6)| ≤ 1 / 100 * 1 := by
        rw [abs_mul]; exact mul_le_mul qb C (abs_nonneg _) (by norm_num)
      have s' := abs_add_le (val q * val (d64 0xbfd7155d1ecd87f6)) (val i)
      have d1 : |(val q - val w * val w) * val (d64 0xbfd7155d1ecd87f6)| ≤ 1 / 2 ^ 60 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (by linarith only [es, w2, e9]) C (abs_nonneg _) (by norm_num)
      rw [hu] at e
      generalize val (d64 0xbfd7155d1ecd87f6) = c at *
      generalize val w * val (d64 0x3fdec719289c9c15) + val (d64 0xbfe71547652857f5) = l at *
      rw [show val (maM false n q (d64 0xbfd7155d1ecd87f6) i) - (val w * val w * c + l) =
        (val (maM false n q (d64 0xbfd7155d1ecd87f6) i) - (val q * c + val i)) + ((val q - val w * val w) * c +
          (val i - l)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      linarith only [e, d1, ei, s, s', qc, ib, p, B, e9]
    obtain ⟨f, e⟩ := key m
    obtain ⟨-, e'⟩ := key .nearest
    refine ⟨f, ?_⟩
    have t := abs_sub_le (val (qV .p0 m w)) (val w * val w * val (d64 0xbfd7155d1ecd87f6) +
        (val w * val (d64 0x3fdec719289c9c15) + val (d64 0xbfe71547652857f5))) (val (qV .p0 .nearest w))
    rw [abs_sub_comm (_ + _)] at t
    linarith only [t, e, e']
  · obtain ⟨fa, va⟩ := dec (w := 0x3fdec71c53b385b2) (q := 4331586889302745 / 9007199254740992) (by decide +kernel)
    obtain ⟨fb, vb⟩ := dec (w := 0xbfe715500c041b5b) (q := -6497358007507803 / 9007199254740992) (by decide +kernel)
    have A : |val (d64 0x3fdec71c53b385b2)| ≤ 1 := by rw [va, abs_of_pos (by norm_num)]; norm_num
    have B : |val (d64 0xbfe715500c041b5b)| ≤ 1 := by rw [vb, abs_of_neg (by norm_num)]; norm_num
    obtain ⟨f, e⟩ := maM_spec false m fw fa fb hw A B (by norm_num)
    obtain ⟨-, e'⟩ := maM_spec false .nearest fw fa fb hw A B (by norm_num)
    refine ⟨f, ?_⟩
    change |val (maM false m w _ _) - val (maM false .nearest w _ _)| ≤ _
    have p : |val w * val (d64 0x3fdec71c53b385b2)| ≤ 1 / 256 * 1 := by
      rw [abs_mul]; exact mul_le_mul hw A (abs_nonneg _) (by norm_num)
    have s := abs_add_le (val w * val (d64 0x3fdec71c53b385b2)) (val (d64 0xbfe715500c041b5b))
    have t := abs_sub_le (val (maM false m w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)))
      (val w * val (d64 0x3fdec71c53b385b2) + val (d64 0xbfe715500c041b5b))
      (val (maM false .nearest w (d64 0x3fdec71c53b385b2) (d64 0xbfe715500c041b5b)))
    rw [abs_sub_comm (_ + _)] at t
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
    have e9 := eta_small
    rw [hu] at e e'
    linarith only [t, e, e', p, s, B, e9]
  · obtain ⟨f, -⟩ := dec (w := 0xbfe71552efd6e75c) (q := -1624342604921303 / 2251799813685248) (by decide +kernel)
    exact ⟨f, by change |val (d64 _) - val (d64 _)| ≤ _; rw [sub_self, abs_zero]; positivity⟩

private theorem tier_q (d : Tier) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    |val (qV d .nearest w)| ≤ 3 / 4 ∧
      |val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * val (qV d .nearest w) -
        Real.logb 2 (1 + val w)| ≤ κq d * |val w| := by
  cases d
  · obtain ⟨-, a, b⟩ := t0_ok.q w fw hw
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num [κq]) (abs_nonneg _))⟩
  · obtain ⟨-, a, b⟩ := t7_ok.q w fw hw
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num [κq]) (abs_nonneg _))⟩
  · exact (t14_ok.q w fw hw).2

/-- **The short logarithm in any mode.** -/
theorem gV_spec (d : Tier) (m : Mode) {L : ℝ} {w kt : Binary64} (H : InM L w kt) :
    Fin64 (gV d m w kt) ∧ |val (gV d m w kt) - L| ≤ κg d * |L| := by
  obtain ⟨fw, fk, hw, wL, L0, hL, err⟩ := H
  obtain ⟨fQ, dq⟩ := qV_near d m fw hw
  obtain ⟨bQn, aQ⟩ := tier_q d fw hw
  obtain ⟨fC, vC⟩ := dec (w := wC1) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  push_cast at vC
  have l0 := abs_nonneg L
  have w0 := abs_nonneg (val w)
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  have e0 : η ≤ 1 / 2 ^ 80 * |L| := by
    have := eta_small
    have := mul_le_mul_of_nonneg_left L0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    norm_num at this ⊢
    linarith only [this]
  have bk : |val kt| ≤ 200 := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    linarith only [a, b, Mathri.Real.abs_logb2_one_add_le hw, hw, hL]
  obtain ⟨fs, es, -⟩ := rm_mul m fw fw hw hw (by norm_num)
  change Fin64 (mul64M m w w) at fs
  change |val (mul64M m w w) - val w * val w| ≤ 2 * u * |val w * val w| + 2 * η at es
  have w2 : |val w * val w| ≤ 1 / 200 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul hw wL w0 (by norm_num)).trans (by linarith only [l0])
  have bs' : |val (mul64M m w w)| ≤ 1 := by
    have ab := abs_le_of_sub es
    rw [hu] at ab
    linarith only [ab, eta_small, w2, hL]
  have hC : |val (d64 wC1)| ≤ 1443 / 1000 := by
    rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fp, ep⟩ := maM_spec false m fw fC fk hw hC bk (by norm_num)
  have wc : |val w * val (d64 wC1)| ≤ 16 / 10 * |L| := by
    rw [abs_mul]
    exact (mul_le_mul wL hC (abs_nonneg _) (by positivity)).trans (by linarith only [l0])
  have kl : |val kt| ≤ 3 * |L| := by
    have a := abs_le_of_sub err
    have b := abs_sub (val kt + Real.logb 2 (1 + val w)) (Real.logb 2 (1 + val w))
    rw [add_sub_cancel_right] at b
    have c := Mathri.Real.abs_logb2_one_add_le hw
    linarith only [a, b, c, wL, l0]
  change Fin64 (maM false m _ _ (maM false m w (d64 wC1) kt)) ∧
    |val (maM false m _ _ (maM false m w (d64 wC1) kt)) - L| ≤ _
  generalize maM false m w (d64 wC1) kt = p at *
  generalize qV d m w = q at *
  generalize val (qV d .nearest w) = qn at *
  generalize mul64M m w w = s at *
  rw [hu] at es ep
  have sm := abs_add_le (val w * val (d64 wC1)) (val kt)
  have bQ : |val q| ≤ 76 / 100 := by
    have := abs_le_of_sub dq
    linarith only [this, bQn]
  have bp : |val p| ≤ 5 * |L| := by
    have a := abs_le_of_sub ep
    linarith only [a, sm, wc, kl, e0, l0]
  obtain ⟨fg, eg⟩ := maM_spec false m fs fQ fp bs' (B := 1) (by linarith only [bQ])
    (C := 1000) (by linarith only [bp, hL]) (by norm_num)
  refine ⟨fg, ?_⟩
  rw [hu] at eg
  have ab : |val s| ≤ 1 / 100 * |L| := by
    have := abs_le_of_sub es
    linarith only [this, w2, e0, l0]
  have sQ : |val s * val q| ≤ 1 / 100 * |L| * 1 := by
    rw [abs_mul]; exact mul_le_mul ab (by linarith only [bQ]) (abs_nonneg _) (by positivity)
  have sp := abs_add_le (val s * val q) (val p)
  have q1 : |(val s - val w * val w) * val q| ≤ (1 / 2 ^ 52 * |L|) * 1 := by
    rw [abs_mul]
    exact mul_le_mul (by linarith only [es, w2, e0, l0]) (by linarith only [bQ]) (abs_nonneg _) (by positivity)
  have q2 : |val w * val w * (val q - qn)| ≤ 1 / 200 * |L| * (1 / 2 ^ 48) := by
    rw [abs_mul]; exact mul_le_mul w2 dq (abs_nonneg _) (by positivity)
  have aQ' : |val w * (3248660424278399 / 2251799813685248) + val w ^ 2 * qn - Real.logb 2 (1 + val w)| ≤
      (κg d - 1 / 10 ^ 12) * |L| := by
    refine aQ.trans ((mul_le_mul_of_nonneg_left wL (by cases d <;> norm_num [κq])).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ l0
    cases d <;> norm_num [κg, κq]
  rw [← vC] at aQ'
  have id : val (maM false m s q p) - L =
      (val (maM false m s q p) - (val s * val q + val p)) + ((val s - val w * val w) * val q +
        (val w * val w * (val q - qn) + ((val p - (val w * val (d64 wC1) + val kt)) +
          ((val w * val (d64 wC1) + val w ^ 2 * qn - Real.logb 2 (1 + val w)) +
            (val kt + Real.logb 2 (1 + val w) - L))))) := by ring
  rw [id]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))))))).trans ?_
  have l1 : (κg d - 1 / 10 ^ 12) * |L| = κg d * |L| - 1 / 10 ^ 12 * |L| := by ring
  rw [l1] at aQ'
  linarith only [eg, q1, q2, ep, aQ', err, sp, sQ, bp, sm, wc, kl, e0, l0]

end Mathri.Pow.F32.Any.Lite
