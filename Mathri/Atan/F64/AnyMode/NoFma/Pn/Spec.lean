/-
The programs on `x·S(x²)` without FMA in the directed modes (`Mathri.Atan.F64.AnyMode.NoFma.Pn.asinFn`,
…): what their evaluation in the mode `m` is, and that with a table that passes the fast path is
faithful (the tight programs) or within `2^p` ulp (the loose ones); every other input takes the
faithful program.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Kernel
public import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec
public import Mathri.Atan.Geo.Asin4
public import Mathri.Atan.Spec
public import Mathri.F64.ModeDD
public import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.P0.SpecAcos

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Atan.Geo Mathri.ArcGeo FloatLib.Floats
open Mathri.Exp2 (quickShellF)
open Mathri.Exp (quickShell_ge)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

abbrev pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-! ## The programs in the mode `m` -/

private theorem under_get {Γ : List Ty} (m : Mode) (j : BitVec 32) (ρ : Env Γ) : ∀ (n : ℕ)
    (σ : Env (SL.Ctx (.u32 :: Γ) n)), Ext j ρ n σ → σ.get (under n) = j
  | 0, σ, h => by
    have h' : σ = Env.cons j ρ := h
    rw [h']; rfl
  | n + 1, .cons _ σ, h => under_get m j ρ n σ h

theorem loadIR_evalM {Γ : List Ty} {t : Ty} (m : Mode) (j : BitVec 32) (ρ : Env Γ) :
    ∀ (cs : List Col) (n : ℕ) (k : Exp (SL.Ctx (.u32 :: Γ) (SL.bump cs.length n)) t)
      (σ : Env (SL.Ctx (.u32 :: Γ) n)) {i : ℕ}, Ext j ρ n σ →
      ∃ τ, (loadIR cs n k i).evalM m pool σ = k.evalM m pool τ ∧
        SL.vals _ τ = (cs.map (·.at j)).reverse ++ SL.vals n σ
  | [], n, k, σ, _, _ => ⟨σ, rfl, rfl⟩
  | c :: cs, n, k, σ, _, h => by
    obtain ⟨τ, h1, h2⟩ := loadIR_evalM m j ρ cs (n + 1) k (Env.cons (c.at j) σ) h
    refine ⟨τ, Eq.trans ?_ h1, h2.trans ?_⟩
    · simp only [loadIR, Exp.evalM, under_get m j ρ n σ h]
      rfl
    · simp [SL.vals]

/-- The kernel's continuation runs on the environment after the operations. -/
theorem kerNIR_evalM {cs : List Col} {os : List SL.Op} {t : Ty} (m : Mode)
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) t) (x : Binary64) :
    ∃ τ : Env (SL.Ctx [.u32, .f64, .f64] (SL.bump cs.length 2)),
      (kerNIR true cs os k).evalM m pool (.cons x .nil) =
        k.evalM m pool (SL.runEnvM m os _ τ) ∧
      SL.vals _ τ = inputsM m cs x := by
  obtain ⟨τ, h1, h2⟩ := loadIR_evalM m (rowJ true (uM m x))
    (.cons (uM m x) (.cons x .nil)) cs 2 (.note polyNote (SL.compile os _ k))
    (Env.cons (hi x 27) (Env.cons x (Env.cons (rowJ true (uM m x)) (.cons (uM m x) (.cons x .nil)))))
    (i := 0) (ext_one _ _ _)
  refine ⟨τ, ?_, h2⟩
  rw [← SL.compile_evalM]
  refine Eq.trans ?_ h1
  rfl

/-- The kernel's value `i`. -/
theorem kerNIR_var {cs : List Col} {os : List SL.Op} (m : Mode) (i : ℕ) (x : Binary64) :
    (kerNIR true cs os (SL.varIR _ i)).evalM m pool (.cons x .nil) =
      (kerM m cs os x).getD i (SL.word 0) := by
  obtain ⟨τ, h1, h2⟩ := kerNIR_evalM (cs := cs) (os := os) m (SL.varIR _ i) x
  rw [h1, SL.varIR_evalM, SL.vals_runEnvM, h2]
  rfl

/-- A continuation of the two values `i` and `j`. -/
theorem kerNIR_hl {cs : List Col} {os : List SL.Op} (m : Mode) (i j : ℕ)
    (body : Exp (.f64 :: .f64 :: SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) .f64)
    (x : Binary64) :
    ∃ τ, (kerNIR true cs os (hlIR _ i j body)).evalM m pool (.cons x .nil) =
      body.evalM m pool (.cons ((kerM m cs os x).getD j (SL.word 0))
        (.cons ((kerM m cs os x).getD i (SL.word 0)) τ)) := by
  obtain ⟨τ, h1, h2⟩ := kerNIR_evalM (cs := cs) (os := os) m (hlIR _ i j body) x
  refine ⟨SL.runEnvM m os _ τ, ?_⟩
  rw [h1]
  simp only [hlIR, Exp.evalM]
  have e : SL.vals _ (SL.runEnvM m os _ τ) = kerM m cs os x := by rw [SL.vals_runEnvM, h2]; rfl
  have e2 := SL.varIR_evalM (Γ := [.u32, .f64, .f64]) m pool (SL.after os (SL.bump cs.length 2) + 1)
    (j + 1) (.cons ((kerM m cs os x).getD i (SL.word 0)) (SL.runEnvM m os _ τ))
  have e1 : (SL.varIR (Γ := [.u32, .f64, .f64]) (SL.after os (SL.bump cs.length 2)) i).evalM m pool
      (SL.runEnvM m os _ τ) = (kerM m cs os x).getD i (SL.word 0) := by
    rw [SL.varIR_evalM, e]
  rw [e1]
  congr 2
  refine e2.trans ?_
  change (_ :: SL.vals _ (SL.runEnvM m os _ τ)).getD (j + 1) (SL.word 0) = _
  rw [e, List.getD_cons_succ]

/-- The shell of the tight programs in the mode `m`. -/
theorem shellIR_runM (m : Mode) (lo hi : BitVec 64) (cs : List Col) (os : List SL.Op)
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) .f64)
    (e : Exp [.f64] .f64) (slow : Fn1D) (cold name : String) (x : Binary64) :
    (shellIR lo hi cs os k e slow cold name).runM m x =
      quickShellF lo hi (fun x => (kerNIR true cs os k).evalM m pool (.cons x .nil))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          lo.toNat then e.evalM m pool (.cons x .nil) else slow.runM m x) x := by
  unfold shellIR Fn1D.runM quickShellF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- What is below the range `[lo, hi)` is not in it, by the test of one subtraction. -/
theorem not_in_of_lt {a lo lo' hi : BitVec 64} (h : lo'.toNat ≤ lo.toNat) (hlh : lo.toNat ≤ hi.toNat)
    (ha : a.toNat < lo'.toNat) : ¬ (a - lo).toNat < (hi - lo).toNat := by
  have h1 := lo.isLt
  have h2 := hi.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega),
    show 2 ^ 64 - lo.toNat + hi.toNat = 2 ^ 64 + (hi.toNat - lo.toNat) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The same with the tests in the other order. -/
theorem shellTIR_runM (m : Mode) {lo hi : BitVec 64} (hlh : lo.toNat ≤ hi.toNat) (cs : List Col)
    (os : List SL.Op) (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) .f64)
    (e : Exp [.f64] .f64) (slow : Fn1D) (cold name : String) (x : Binary64) :
    (shellTIR lo hi cs os k e slow cold name).runM m x =
      quickShellF lo hi (fun x => (kerNIR true cs os k).evalM m pool (.cons x .nil))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          lo.toNat then e.evalM m pool (.cons x .nil) else slow.runM m x) x := by
  unfold shellTIR Fn1D.runM quickShellF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (not_in_of_lt le_rfl hlh h1)

/-! ## The values are good -/

/-- `g` is a faithful value of `v`, within `2^p` ulp. -/
def Near (g : Binary64) (v : ℝ) (p : ℤ) : Prop := Fin64 g ∧ |val g - v| ≤ 2 ^ p * ulp v

theorem near_weaken {g : Binary64} {v : ℝ} (h : Fin64 g ∧ |val g - v| ≤ ulp v) {p : ℤ} (hp : 0 ≤ p) :
    Near g v p :=
  ⟨h.1, h.2.trans (le_mul_of_one_le_left ((mul_nonneg (by positivity) (abs_nonneg _)).trans
    (ulp_ge _)) (one_le_zpow₀ (by norm_num) hp))⟩

/-- The last addition of the tight programs. -/
theorem HL.fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {v : ℝ} {h l : Binary64}
    (H : HL v h l) : Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have hv := H.v0
  have h0 := abs_nonneg v
  have k1 := abs_sub_abs_le_abs_sub v (val h + val l)
  rw [abs_sub_comm] at k1
  have k2 := abs_add_le (val h) (val l)
  have k4 := abs_sub_abs_le_abs_sub (val h + val l) v
  have k3 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_neg, sub_neg_eq_add] at k3
  have e := H.err
  have lw := H.low
  have v1 := H.v1
  have big : (8 : ℝ) ≤ 2 ^ (1000 : ℤ) := by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (3 : ℤ) ≤ 1000))
    norm_num
  have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 901 := by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -901)).trans ?_
    rw [zpow_neg, one_div]; norm_cast
  have hh : 1 / 2 ^ 901 ≤ |val h| := by
    have : (1 : ℝ) / 2 ^ 901 = 1 / 2 ^ 900 / 2 := by rw [pow_succ]; ring
    linarith only [hv, k1, k2, e, lw, this]
  refine fixDD_faithful hm H.fh H.fl (small.trans hh) (le_trans ?_ big) ?_
    (small.trans (le_trans (by norm_num) hv)) (e.trans (mul_le_mul_of_nonneg_right (by norm_num) h0))
  · linarith only [k3, k4, e, lw, v1, h0]
  · linarith only [k1, k2, e, lw, h0]

/-- A relative `1/D` in ulps. -/
theorem near_of_rel {g : Binary64} {v : ℝ} (f : Fin64 g) {D q : ℕ} (h : |val g - v| * D ≤ |v|)
    (hD : 2 ^ (53 - q) ≤ D) (hq : q ≤ 53) {p : ℤ} (hp : (q : ℤ) ≤ p) : Near g v p := by
  refine ⟨f, ?_⟩
  have hD' : (2 : ℝ) ^ (53 - q) ≤ D := by exact_mod_cast hD
  have e1 : (2 : ℝ) ^ (53 - q) * 2 ^ q = 2 ^ 53 := by rw [← pow_add, Nat.sub_add_cancel hq]
  have k := (mul_le_mul_of_nonneg_left hD' (abs_nonneg (val g - v))).trans h
  have k2 := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ q)
  rw [mul_assoc, e1] at k2
  have u := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have u0 : 0 ≤ ulp v := le_trans (by positivity) u
  have m := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ q)
  have z : (2 : ℝ) ^ q ≤ 2 ^ p := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z u0)
  linarith only [k2, m]

/-! ## The inputs of the fast path -/

/-- What the range of the table says of `x`. -/
private theorem in_range {x : Binary64} (h2 : |val x| < 16351 / 16384) :
    |val x| ≤ 1 ∧ val x ^ 2 ≤ xMax true := by
  refine ⟨h2.le.trans (by norm_num), ?_⟩
  simp only [xMax, ↓reduceIte]
  rw [← sq_abs]
  have := mul_self_le_mul_self (abs_nonneg _) h2.le
  rw [← sq] at this; norm_num at this ⊢; linarith only [this]

private theorem acos_big {x : ℝ} (h : |x| < 16351 / 16384) : 1 / 2 ^ 8 ≤ Real.arccos x := by
  have h1 : |x| ≤ 1 := h.le.trans (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 h1
  have c := Real.cos_arccos a b
  have k := Real.one_sub_sq_div_two_le_cos (x := Real.arccos x)
  rw [c] at k
  have f0 := Real.arccos_nonneg x
  have x2 := (le_abs_self x).trans_lt h
  by_contra hc
  have := mul_self_lt_mul_self f0 (not_le.1 hc)
  rw [← sq, ← sq] at this
  norm_num at this k x2
  linarith only [this, k, x2]

private theorem hi_word : wordAbs wHiS.toNat = 16351 / 16384 := by
  change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num

/-- The range of the tight and loose `asin`. -/
private theorem asin_range (lo : BitVec 64) (hlo : lo = wLoS + 1 ∨ lo = wLoS) (fast slow : Binary64 → Binary64)
    (x : Binary64) :
    Fin64 x ∧ 1 / 2 ^ 60 ≤ |val x| ∧ |val x| < 16351 / 16384 ∧ quickShellF lo wHiS fast slow x = fast x ∨
      quickShellF lo wHiS fast slow x = slow x := by
  have h1 : 2 ^ 52 ≤ lo.toNat := by rcases hlo with rfl | rfl <;> decide
  have h2 : lo.toNat ≤ wHiS.toNat := by rcases hlo with rfl | rfl <;> decide
  have h3 : 1 / 2 ^ 60 ≤ wordAbs lo.toNat := by
    rcases hlo with rfl | rfl
    · change _ ≤ wordAbs 0x3e50000000000001; unfold wordAbs; norm_num
    · change _ ≤ wordAbs 0x3e50000000000000; unfold wordAbs; norm_num
  rcases quickShell_ge h1 h2 (by decide) rfl hi_word fast slow x with ⟨a, b, c, d⟩ | e
  · exact .inl ⟨a, h3.trans b, c, d⟩
  · exact .inr e

private theorem acos_range (fast slow : Binary64 → Binary64) (x : Binary64) :
    Fin64 x ∧ 1 / 2 ^ 60 ≤ |val x| ∧ |val x| < 16351 / 16384 ∧
        quickShellF wLoC wHiS fast slow x = fast x ∨
      quickShellF wLoC wHiS fast slow x = slow x := by
  rcases quickShell_ge (lo := wLoC) (hi := wHiS) (Lo := 1 / 2 ^ 55) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) hi_word fast slow x with
    ⟨a, b, c, d⟩ | e
  · exact .inl ⟨a, le_trans (by norm_num) b, c, d⟩
  · exact .inr e

/-! ## The four programs -/

/-- What the alternative of `asin` must give on a finite `x`: the faithful program, or a good value. -/
def AsinGood (m : Mode) (p : ℤ) (g x : Binary64) : Prop :=
  g = anfAsinF m x ∨
    (|val x| ≤ 1 ∧ Near g (Real.arcsin (val x)) p ∧ (val x = 0 → g = x))

def AcosGood (m : Mode) (p : ℤ) (g x : Binary64) : Prop :=
  g = anfAcosF m x ∨ (|val x| ≤ 1 ∧ Near g (Real.arccos (val x)) p)

/-- The tiny arm of `asin`. -/
private theorem asin_tiny {m : Mode} {p : ℤ} (hp : 0 ≤ p) {x : Binary64} (fx : Fin64 x)
    (hx : |val x| ≤ 1 / 2 ^ 26) : AsinGood m p x x := by
  refine .inr ⟨hx.trans (by norm_num), near_weaken ⟨fx, ?_⟩ hp, fun _ => rfl⟩
  have k := sp64_asin_tiny hx
  have u := ulp_ge (Real.arcsin (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  exact k.trans (le_of_eq_of_le (by ring) u)

private theorem tiny_bound {lo : BitVec 64} (hlo : lo = wLoS + 1 ∨ lo = wLoS) {x : Binary64}
    (fx : Fin64 x)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < lo.toNat) :
    |val x| ≤ 1 / 2 ^ 26 := by
  have h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3e50000000000000 := by
    rw [word64_abs_toNat] at h
    rcases hlo with rfl | rfl
    · rw [show (wLoS + 1).toNat = 0x3e50000000000000 + 1 from rfl] at h; omega
    · rw [show wLoS.toNat = 0x3e50000000000000 from rfl] at h; omega
  have k := word_cmp fx (c := 0x3e50000000000000) (by norm_num)
  have ew : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
  rcases h'.lt_or_eq with c | c
  · rw [← ew]; exact (k.1 c).le
  · rw [← ew]; exact (k.2.1 c).le

theorem asin_good {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {cs : List Col}
    (hl : cs.length = 10) (hT : TabOKc Asin4.A (rowOK8M Asin4.A (2 ^ 55)) cs)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF (wLoS + 1) wHiS
      (fun x => fixDD m ((kerM m cs asinOps x).getD 20 (SL.word 0))
        ((kerM m cs asinOps x).getD 0 (SL.word 0)))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (wLoS + 1).toNat then x else anfAsinF m x) x) : AsinGood m 0 g x := by
  rw [hg]
  rcases asin_range _ (.inl rfl) _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range h2
    refine .inr ⟨h1, near_weaken (HL.fix hm (ker8M (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl hl hT fx h0 h1 hx))
      le_rfl, fun z => ?_⟩
    rw [z, abs_zero] at h0; norm_num at h0
  · change AsinGood m 0 (if _ then _ else _) x
    split_ifs with t
    · exact asin_tiny le_rfl fx (tiny_bound (.inl rfl) fx t)
    · exact .inl rfl

theorem asinLo_good {m : Mode} {cs : List Col} (hl : cs.length = 6)
    (hT : TabOKc Asin4.A (rowOK4M Asin4.A (2 ^ 35)) cs) {p : ℤ} (hp : 18 ≤ p)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoS wHiS (fun x => (kerM m cs ops4n x).getD 0 (SL.word 0))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoS.toNat then x else anfAsinF m x) x) : AsinGood m p g x := by
  rw [hg]
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  rcases asin_range _ (.inr rfl) _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range h2
    obtain ⟨f, k⟩ := ker4M (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok hl hT fx h0 h1 hx
    refine .inr ⟨h1, near_of_rel (q := 18) f k le_rfl (by norm_num) hp, fun z => ?_⟩
    rw [z, abs_zero] at h0; norm_num at h0
  · change AsinGood m p (if _ then _ else _) x
    split_ifs with t
    · exact asin_tiny hp0 fx (tiny_bound (.inr rfl) fx t)
    · exact .inl rfl

/-- The tiny arm of `acos`. -/
private theorem acos_tiny {m : Mode} {p : ℤ} (hp : 0 ≤ p) {x : Binary64} (fx : Fin64 x)
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLoC.toNat) :
    AcosGood m p (d64 wPI2h) x := by
  rw [word64_abs_toNat, show wLoC.toNat = 0x3c80000000000000 from rfl] at h
  have k := (word_cmp fx (c := 0x3c80000000000000) (by norm_num)).1 h
  have ew : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
  rw [ew] at k
  have t := sp64_acos_tiny k.le
  rw [zpow_zero, one_mul] at t
  exact .inr ⟨k.le.trans (by norm_num), near_weaken ⟨sp64_PI2h.1, t⟩ hp⟩

theorem acos_good {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {cs : List Col}
    (hl : cs.length = 10) (hT : TabOKc Asin4.A (rowOK8cM Asin4.A (3 * 2 ^ 53)) cs)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoC wHiS
      (fun x => fixDD m ((kerM m cs acosOps x).getD 4 (SL.word 0))
        ((kerM m cs acosOps x).getD 0 (SL.word 0)))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoC.toNat then d64 wPI2h else anfAcosF m x) x) : AcosGood m 0 g x := by
  rw [hg]
  rcases acos_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range h2
    exact .inr ⟨h1, near_weaken (HL.fix hm
      (ker8cM (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok le_rfl hl hT fx h0 h1 hx (acos_big h2))) le_rfl⟩
  · change AcosGood m 0 (if _ then _ else _) x
    split_ifs with t
    · exact acos_tiny le_rfl fx t
    · exact .inl rfl

theorem acosLo_good {m : Mode} {cs : List Col} (hl : cs.length = 6)
    (hT : TabOKc Asin4.A (rowOK4cM Asin4.A (2 ^ 34)) cs) {p : ℤ} (hp : 19 ≤ p)
    {x : Binary64} (fx : Fin64 x) {g : Binary64}
    (hg : g = quickShellF wLoC wHiS (fun x => (kerM m cs ops4nc x).getD 0 (SL.word 0))
      (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          wLoC.toNat then d64 wPI2h else anfAcosF m x) x) : AcosGood m p g x := by
  rw [hg]
  rcases acos_range _ _ x with ⟨-, h0, h2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range h2
    obtain ⟨f, k⟩ := ker4cM (A := Asin4.A) m ⟨rfl, rfl⟩ rfl Asin4.ok hl hT fx h0 h1 hx
    exact .inr ⟨h1, near_of_rel (q := 19) f k le_rfl (by norm_num) hp⟩
  · change AcosGood m p (if _ then _ else _) x
    split_ifs with t
    · exact acos_tiny (le_trans (by norm_num) hp) fx t
    · exact .inl rfl

/-! ## What a certified program with such an alternative keeps -/

theorem asin_alt {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AsinSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x, Fin64 x →
      AsinGood m p (g.runM m x) x)
    (m : Mode) (hm : m.InC) : AsinSpec64 (f.runAlt64 g wAnfInf m) p := by
  have H := asin_alt64_nf_spec hp hf "mathri_asin_full_any_nf" m hm
  have key : ∀ x, f.runAlt64 g wAnfInf m x =
        f.runAlt64 (anfAsinFn "mathri_asin_full_any_nf") wAnfInf m x ∨
      (|val x| ≤ 1 ∧ Near (f.runAlt64 g wAnfInf m x) (Real.arcsin (val x)) p ∧
        (val x = 0 → f.runAlt64 g wAnfInf m x = x) ∧ Fin64 x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · have fx := (anf_inf_cond.1 h.2)
      rcases hg m (hm.resolve_left h.1) x fx with e | ⟨a, b, c⟩
      · exact .inl (e.trans (anfAsinFn_runM ..).symm)
      · exact .inr ⟨a, b, c, fx⟩
    · exact .inl rfl
  obtain ⟨h1, ⟨h2, h3⟩⟩ := H
  refine ⟨fun x hx hx1 => ?_, ⟨fun x hx => ?_, fun x hx h0 => ?_⟩⟩
  · rcases key x with e | ⟨-, k, -⟩
    · rw [e]; exact h1 x hx hx1
    · exact k
  · rcases key x with e | ⟨a, -, -, fx⟩
    · rw [e]; exact h2 x hx
    · exact absurd ⟨fx, a⟩ hx
  · rcases key x with e | ⟨-, -, c, -⟩
    · rw [e]; exact h3 x hx h0
    · exact c h0

theorem acos_alt {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AcosSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x, Fin64 x →
      AcosGood m p (g.runM m x) x)
    (m : Mode) (hm : m.InC) : AcosSpec64 (f.runAlt64 g wAnfInf m) p := by
  have H := acos_alt64_nf_spec hp hf "mathri_acos_full_any_nf" m hm
  have key : ∀ x, f.runAlt64 g wAnfInf m x =
        f.runAlt64 (anfAcosFn "mathri_acos_full_any_nf") wAnfInf m x ∨
      (|val x| ≤ 1 ∧ Near (f.runAlt64 g wAnfInf m x) (Real.arccos (val x)) p ∧ Fin64 x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · have fx := (anf_inf_cond.1 h.2)
      rcases hg m (hm.resolve_left h.1) x fx with e | ⟨a, b⟩
      · exact .inl (e.trans (anfAcosFn_runM ..).symm)
      · exact .inr ⟨a, b, fx⟩
    · exact .inl rfl
  obtain ⟨h1, h2⟩ := H
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · rcases key x with e | ⟨-, k, -⟩
    · rw [e]; exact h1 x hx hx1
    · exact k
  · rcases key x with e | ⟨a, -, fx⟩
    · rw [e]; exact h2 x hx
    · exact absurd ⟨fx, a⟩ hx

end Mathri.Atan.F64.AnyMode.NoFma.Pn
