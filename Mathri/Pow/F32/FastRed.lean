/-
The kernel of `Mathri.Pow.F32.FastCore` behind any reduction `FRed`, a guard and a program for `(y, w, kt)`
on `[a, x]`, `x` binary32 (`FRed.OK`), with its three ends:

* `FRed.cr`: `RN(2^X)` (`cr_spec`), polynomials `tCR`;
* `FRed.pn`: `2^X` within `2^p` ulp (`pn_spec`), polynomials of a tier (`TierPN`: `t0`, `t7`, `t14`);
* `FRed.enc`: the binary32 neighbours of `2^X` (`enc_spec`), polynomials `tCR`.

With `nf` they run without FMA, `cr` and `enc` on the polynomials `tCRn`.

Each gives a flag as well, `0` where its result is proved; `pn` answers every input its guard lets in. `powfRed` and `pownfRed` are the reductions of
`powf`, `powrf` and `pownf`.
-/
module

public import Mathri.Pow.F32.FastEnds
public import Mathri.Pow.F32.CR.Fma.FastStage
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F32.FastEndsSpec
import Mathri.Pow.F32.CR.Fma.FastRedN
import Mathri.Pow.F32.Shell
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F64.Cvt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.Log2 (l64TabOK wAdd)
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Lite (Poly)
open Mathri.Pow.F64 (maIR maIR_eval)

set_option exponentiation.threshold 2000

structure FRed (α : Ty) where
  g : Exp [α, .f32] .bool
  red : Exp [α, .f32] (.tup [.f64, .f64, .f64])

/-- What the reduction promises for the exponent `X`. -/
def FRed.OK {α : Ty} (R : FRed α) (X : Binary32 → α.denote → ℝ) : Prop :=
  ∀ (x : Binary32) (a : α.denote), R.g.evalP P0 (.cons a (.cons x .nil)) = true →
    let t := R.red.evalP P0 (.cons a (.cons x .nil))
    ∃ L : ℝ, InK L t.2.1 t.2.2.1 ∧ Fin64 t.1 ∧ 1 / 2 ^ 150 ≤ |val t.1| ∧ |val t.1| ≤ 2 ^ (128 : ℤ) ∧
      |X x a - val t.1 * L| ≤ 1 / 2 ^ 51 * |val t.1 * L|

/-- What the polynomials of a tier are good for. -/
def TierPN (S : Poly) (p : ℤ) : Prop := ∃ κ ε ρ : ℝ, TierOK S κ ε ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ^ 16 ∧ 0 ≤ ε ∧
  ε ≤ 1 / 2 ^ 17 ∧ 120 * κ + 102 / 100 * ε + 1 / 2 ^ 42 ≤ ρ ∧ 0 ≤ p ∧ PNok ρ p

theorem t0_pn {p : ℤ} (hp : 0 ≤ p) : TierPN t0 p :=
  ⟨_, _, 1 / 2 ^ 26, t0_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    hp, .inl ⟨hp, le_rfl⟩⟩

theorem t0n_pn {p : ℤ} (hp : 0 ≤ p) : TierPN t0n p :=
  ⟨_, _, 1 / 2 ^ 26, t0n_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    hp, .inl ⟨hp, le_rfl⟩⟩

theorem t7n_pn : TierPN t7n 7 :=
  ⟨_, _, 1 / 2 ^ 17 * (9 / 10), t7n_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    by norm_num, .inr ⟨by norm_num, by norm_num⟩⟩

theorem t7_pn : TierPN t7 7 :=
  ⟨_, _, 1 / 2 ^ 17 * (9 / 10), t7_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    by norm_num, .inr ⟨by norm_num, by norm_num⟩⟩

theorem t14_pn : TierPN t14 14 :=
  ⟨_, _, 1 / 2 ^ 10 * (97 / 100), t14_ok, by positivity, by norm_num, by positivity, by norm_num, by norm_num,
    by norm_num, .inr ⟨by norm_num, by norm_num⟩⟩

namespace FRed

variable {α : Ty} (R : FRed α) (E : List (BitVec 64))

/-- The polynomials of `cr` and `enc`. -/
def tC (nf : Bool) : Poly := match nf with
  | false => tCR
  | true => tCRn

theorem tC_ok (nf : Bool) : TierOK (tC nf) (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) (652 / 1000 / 2 ^ 40) := by
  cases nf
  · exact ⟨tCR_ok.q, fun r a b => ⟨(tCR_ok.p r a b).1, (tCR_ok.p r a b).2.1, (tCR_ok.p r a b).2.2.trans (by norm_num)⟩⟩
  · exact tCRn_ok

def cr (nf : Bool := false) : Exp [α, .f32] (.tup [.f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (fkKIR nf (tC nf) E loN szN endCR (farCR nf (tC nf) E))
def pn (S : Poly) (nf : Bool := false) : Exp [α, .f32] (.tup [.f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (fkKIR nf S E loA szA endPN farPN)
def enc (nf : Bool := false) : Exp [α, .f32] (.tup [.f32, .f32, .u64]) :=
  .unpack (names := ["y", "w", "kt"]) R.red (fkKIR nf (tC nf) E loN szN endIN (farIN nf (tC nf) E))

variable {R E} {X : Binary32 → α.denote → ℝ} {T : List (BitVec 64)}

/-- The two sides of the test, with `t` and what holds of it. -/
private theorem kern (nf : Bool) (hR : R.OK X) {S : Poly} {κ ε : ℝ} (hS : TierOK S κ ε)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2 ^ 16) {lo sz : BitVec 64} {τ : Ty} {f : ∀ {Γ : List Ty}, Exp (KE Γ) τ}
    {d : ∀ {Γ : List Ty}, Exp (.u64 :: .f64 :: .f64 :: Γ) τ}
    {F : Binary64 → Binary64 → τ.denote} {D : Binary64 → τ.denote}
    (hf : ∀ {Γ : List Ty} e T r n v t (ρ : Env Γ),
      f.evalP P0 (.cons e (.cons T (.cons r (.cons n (.cons v (.cons t ρ)))))) = F e t)
    (hd : ∀ {Γ : List Ty} t (ρ : Env Γ), d.evalP P0 (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (t + d64 wS))) (.cons (t + d64 wS) (.cons t ρ))) = D t) {x : Binary32} {a : α.denote}
    (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true) :
    ∃ (t : Binary64) (L Y g : ℝ), Fin64 t ∧ |X x a - Y * L| ≤ 1 / 2 ^ 51 * |Y * L| ∧ TOK (X x a) Y L κ (val t) g ∧
      (Exp.unpack (names := ["y", "w", "kt"]) R.red (fkKIR nf S E lo sz (@f) (@d))).evalP P0 (.cons a (.cons x .nil)) =
        if rng lo sz t = true then F (fkEP S.P E t nf) t else D t := by
  obtain ⟨L, H, fy, hy0, hy, hX⟩ := hR x a hg
  obtain ⟨ft, ht⟩ := t_spec nf hS hκ0 hκ H fy hy0 hy hX
  exact ⟨_, L, _, _, ft, hX, ht, fkKIR_eval nf S E lo sz hf hd _ _ _ _⟩

theorem pn_spec {nf : Bool} (hR : R.OK X) (hT : p0TabOK T = true) {S : Poly} {p : ℤ} (hS : TierPN S p) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true) :
    Close32 ((R.pn (fkExp T) S nf).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) p := by
  obtain ⟨κ, ε, ρ, hS, h1, h2, h3, h4, h5, hp, h6⟩ := hS
  obtain ⟨t, L, Y, g, ft, hX, ht, he⟩ := kern nf (E := fkExp T) (lo := loA) (sz := szA) hR hS h1 h2 (f := endPN) (d := farPN)
    (F := fun e _ => (rndF e, 0#64, ())) (D := farPNv) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl) hg
  unfold pn
  rw [he]
  split_ifs with h
  · exact endPN_spec (fk_spec hT nf hS h1 h2 h3 h4 h5 ft hX ht h) h6
  · exact farPN_spec hp ft ht.hX h

private theorem cr38 : 120 * (115 / 100 / 2 ^ 46 + 1 / 2 ^ 60) + 102 / 100 * (652 / 1000 / 2 ^ 40) + 1 / 2 ^ 42 ≤
    (9 / 10 / 2 ^ 38 : ℝ) := by norm_num

private theorem eok_le {ρ ρ' X : ℝ} {e : Binary64} (H : EOK ρ X e) (h : ρ ≤ ρ') : EOK ρ' X e :=
  ⟨H.fin, H.lo, H.hi, H.err.trans (mul_le_mul_of_nonneg_right h ((F32.two_zpow_pos _).le.trans H.lo))⟩

theorem cr_spec {nf : Bool} (hR : R.OK X) (hT : p0TabOK T = true) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.cr (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).2.1 = 0#64) :
    RN32 ((R.cr (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).1 ((2 : ℝ) ^ X x a) := by
  obtain ⟨t, L, Y, g, ft, hX, ht, he⟩ := kern nf (E := fkExp T) (lo := loN) (sz := szN) hR (tC_ok nf) (by positivity)
    (by norm_num) (f := endCR) (d := farCR nf (tC nf) (fkExp T)) (F := fun e _ => (rndF e, fkFlagC e, ()))
    (D := fun t => farCRv (tC nf).P (fkExp T) t nf) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ => farCR_eval _ _ _ _ _) hg
  unfold cr at h ⊢
  rw [he] at h ⊢
  split_ifs at h ⊢ with hr
  · exact endCR_spec (eok_le (fkN_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity) (by norm_num) cr38 ft hX
      ht hr) (by norm_num)) h
  · exact farCR_spec ft ht.hX le_rfl (fk_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity)
      (by norm_num) cr38 ft hX ht) h

theorem enc_spec {nf : Bool} (hR : R.OK X) (hT : p0TabOK T = true) {x : Binary32}
    {a : α.denote} (hg : R.g.evalP P0 (.cons a (.cons x .nil)) = true)
    (h : ((R.enc (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).2.2.1 = 0#64) :
    F32.EnclX ((R.enc (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).1
      ((R.enc (fkExp T) nf).evalP P0 (.cons a (.cons x .nil))).2.1 ((2 : ℝ) ^ X x a) := by
  obtain ⟨t, L, Y, g, ft, hX, ht, he⟩ := kern nf (E := fkExp T) (lo := loN) (sz := szN) hR (tC_ok nf) (by positivity)
    (by norm_num) (f := endIN) (d := farIN nf (tC nf) (fkExp T)) (F := fun e t => nbr (wNear e t))
    (D := fun t => farINv (tC nf).P (fkExp T) t nf) (fun _ _ _ _ _ _ _ => endIN_eval _ _ _ _ _ _ _)
    (fun _ _ => farIN_eval _ _ _ _ _) hg
  unfold enc at h ⊢
  rw [he] at h ⊢
  split_ifs at h ⊢ with hr
  · exact endIN_spec ft ht.hX ht.t0 (eok_le (fkN_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity)
      (by norm_num) cr38 ft hX ht hr) (by norm_num)) h
  · exact farIN_spec ft ht.hX le_rfl (fk_spec hT nf (tC_ok nf) (by positivity) (by norm_num) (by positivity)
      (by norm_num) cr38 ft hX ht) h

end FRed

/-! ## `powf` and `pownf` -/

/-- `w`, without FMA for `nf`. -/
def fkW (nf : Bool) (T : List (BitVec 64)) (x : Binary32) : Binary64 := match nf with
  | false => (fkIn T x).1
  | true => fkInN T x

/-- `(w, kt)` on `[x, …]`, then `k` on `[kt, w, j, u, ix, x, …]`. -/
def fkInIR (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u64 :: .f32 :: Γ) t) : Exp (.f32 :: Γ) t :=
  .note (.rem "log2 x = kt + log2(1 + w): z = 2^-k*x, w = z*R[j] - 1 (exact), kt = k - log2 R[j]") <|
  .let_ "ix" (.bits64 (.ext (v# 0)))
  (.let_ "u" (.iadd (.bits (v# 1)) (.word 0x00ccaaaa#32))
  (.let_ "j" (.shl (.and (.shr (v# 0) 16) (.word 127#32)) 1)
  (.let_ "w" (maIR nf (.ofBits64 (.iadd (.isub (v# 2) (.and (.iadd (v# 2) (.word wAdd))
      (.word 0xfff0000000000000#64))) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table "" T (v# 0))) (.f64 wM1))
  (.let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.zext (.shr (v# 2) 23))))
      (.f64 wK)) (.ofBits64 (.table "" T (.iadd (v# 1) (.word 1#32)))))
    k))))

theorem fkInIR_eval (nf : Bool) (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    {k : Exp (.f64 :: .f64 :: .u32 :: .u32 :: .u64 :: .f32 :: Γ) t} (x : Binary32) (ρ : Env Γ)
    {f : Binary64 → Binary64 → t.denote}
    (hk : ∀ kt w j u ix, k.evalP P0 (.cons kt (.cons w (.cons j (.cons u (.cons ix (.cons x ρ)))))) = f w kt) :
    (fkInIR nf T k).evalP P0 (.cons x ρ) = f (fkW nf T x) (fkIn T x).2 := by
  simp only [fkInIR, Exp.evalP, Env.get, hk, maIR_eval]
  cases nf <;> rfl

/-- The guard of `powf`. -/
def powfG' : Exp [.f32, .f32] .bool := fkDomIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32))

/-- The guard of `pownf` and `rootnf`: `x` positive, normal and not `1`, `n ≠ 0`. A `|n| > 2^53` is rounded to a
binary64, which the kernels leave room for. -/
def pownfG' : Exp [.u64, .f32] .bool :=
  .eq (.or (.or (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32))
      (.word 0#32) (.word 1#32))
    (.ite (.eq (.bits (v# 1)) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#32) (.word 0#32))) (.word 0#32)

/-- `pownfG'` without `n ≠ 0`. -/
def pownfGz : Exp [.u64, .f32] .bool :=
  .eq (.or (.ite (.ult (.isub (.bits (v# 1)) (.word 0x00800000#32)) (.word 0x7f000000#32))
      (.word 0#32) (.word 1#32))
    (.ite (.eq (.bits (v# 1)) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))) (.word 0#32)

theorem pownfGz_of {x : Binary32} {n : BitVec 64} (h : pownfGz.evalP P0 (.cons n (.cons x .nil)) = true)
    (hn : n ≠ 0#64) : pownfG'.evalP P0 (.cons n (.cons x .nil)) = true := by
  have e : (if decide (n = 0#64) then 1#32 else 0#32 : BitVec 32) = 0#32 :=
    ite_eq_right (by rw [decide_eq_true_iff]; exact hn)
  refine decide_eq_true ?_
  refine (congrArg₂ (· ||| ·) (of_decide_eq_true h) e).trans ?_
  change (0#32 ||| 0#32 : BitVec 32) = 0#32
  decide

theorem powfG'_dom {x y : Binary32} (h : powfG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧
      ExecFloat.Binary.toNatBits x ≠ 0x3f800000 ∧ F32.val x ≠ 1 ∧ F32.Fin32 y ∧ F32.val y ≠ 0 :=
  dom_spec h

private theorem or3 {a c d : Prop} [Decidable a] [Decidable c] [Decidable d]
    (h : decide ((((if a then 0#32 else 1#32) |||
      (if c then 1#32 else 0#32)) ||| (if d then 1#32 else 0#32)) = 0#32) = true) : a ∧ ¬ c ∧ ¬ d := by
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h12
  refine ⟨?_, ?_, ?_⟩
  · by_contra g; rw [ite_eq_right g] at h1; exact absurd h1 (by decide)
  · intro g; rw [ite_eq_left g] at h2; exact absurd h2 (by decide)
  · intro g; rw [ite_eq_left g] at h3; exact absurd h3 (by decide)

theorem pownfG'_dom {x : Binary32} {n : BitVec 64} (h : pownfG'.evalP P0 (.cons n (.cons x .nil)) = true) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23 ∧ F32.val x ≠ 1 ∧
      n ≠ 0#64 := by
  obtain ⟨a, c, d⟩ := or3 h
  obtain ⟨x1, x2, -, x4⟩ := dom_x (of_decide_eq_true a) (fun e => c (decide_eq_true e))
  exact ⟨x1, x2, x4, fun e => d (decide_eq_true e)⟩

/-- `|log2 x| ≤ 128`. -/
theorem log_le128 {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) : |Real.logb 2 (F32.val x)| ≤ 128 := by
  obtain ⟨-, p, v⟩ := word_pos h1 h2
  obtain ⟨b1, b2⟩ := F32.wordAbs32_bounds (ExecFloat.Binary.toNatBits x)
  rw [← v] at b1 b2
  have c1 : (2 : ℝ) ^ (-128 : ℝ) ≤ F32.val x := by
    rw [show (-128 : ℝ) = ((-128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1
  have c2 : F32.val x ≤ (2 : ℝ) ^ (128 : ℝ) := by
    rw [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact b2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact abs_le.2 ⟨(Real.le_logb_iff_rpow_le (by norm_num) p).2 c1,
    (Real.logb_le_iff_le_rpow (by norm_num) p).2 c2⟩

private theorem tiny_le {y : Binary32} (fy : F32.Fin32 y) (y0 : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  obtain ⟨m, e, h, -, he⟩ := F32.onGrid_val fy
  have m0 : m ≠ 0 := fun g => y0 (by rw [h, g, Int.cast_zero, zero_mul])
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
  rw [h, abs_mul, abs_of_pos (F32.two_zpow_pos e)]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (F32.two_zpow_pos e).le m1)

/-- `powf` and `powrf`: `y` as a binary64. -/
def powfRed (T : List (BitVec 64)) (nf : Bool := false) : FRed .f32 where
  g := powfG'
  red := .let_ "y" (.ext (v# 0)) (.let_ "" (v# 2) (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

/-- `pownf`: `n` as a binary64. -/
def pownfRed (T : List (BitVec 64)) (nf : Bool := false) : FRed .u64 where
  g := pownfG'
  red := .let_ "y" (.cvt64 (v# 0)) (.let_ "" (v# 2) (fkInIR nf T (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

variable {R Lh Ll : List (BitVec 64)}

theorem fkW_ok (nf : Bool) (hL : l64TabOK R Lh Ll = true) {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (h3 : F32.val x ≠ 1) :
    InK (Real.logb 2 (F32.val x)) (fkW nf (fkTab R Lh Ll) x) (fkIn (fkTab R Lh Ll) x).2 := by
  have H := (fkIn_spec hL h1 h2 h3).toK (log_le128 h1 h2)
  cases nf
  · exact H
  · obtain ⟨a, b⟩ := fkInN_val hL h1 h2; exact H.congr a b

theorem powfRed_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (powfRed (fkTab R Lh Ll) nf).OK fun x y => F32.val y * Real.logb 2 (F32.val x) := by
  intro x y h
  obtain ⟨x1, x2, -, x4, fy, y0⟩ := powfG'_dom h
  obtain ⟨fe, ve⟩ := ext_spec fy
  unfold powfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf (fkTab R Lh Ll) x _ (f := fun w kt => (extF y, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨_, fkW_ok nf hL x1 x2 x4, fe, ?_, by rw [ve]; exact abs_le_128 fy, ?_⟩
  · rw [ve]
    exact le_trans (by norm_num) (tiny_le fy y0)
  rw [ve, sub_self, abs_zero]; positivity

theorem cvt_mul' {n v : ℝ} (h : |n - v| ≤ 102 / 100 / 2 ^ 53 * |v|) (L : ℝ) :
    |n * L - v * L| ≤ 1 / 2 ^ 51 * |v * L| :=
  (cvt_mul h L).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem pownfRed_ok {nf : Bool} (hL : l64TabOK R Lh Ll = true) :
    (pownfRed (fkTab R Lh Ll) nf).OK fun x n => n.toInt * Real.logb 2 (F32.val x) := by
  intro x n h
  obtain ⟨x1, x2, x4, h0⟩ := pownfG'_dom h
  obtain ⟨fy, ey, y0, by'⟩ := cvt64_near h0
  unfold pownfRed
  simp only [Exp.evalP, Env.get]
  rw [fkInIR_eval nf (fkTab R Lh Ll) x _ (f := fun w kt => (cvt64F n, w, kt, ())) (fun _ _ _ _ _ => rfl)]
  refine ⟨_, fkW_ok nf hL x1 x2 x4, fy, le_trans (by norm_num) y0,
    by'.trans (by norm_num), cvt_mul' ey _⟩

end Mathri.Pow.F32.Fast
