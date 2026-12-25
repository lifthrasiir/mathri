/-
The fast path of the binary64 `atanpi_in` with FMA (`asinpi_in` and `acospi_in` have a shell of their
own, `Mathri.Atanpi.rowInF`): the kernel `s + L` of the first stage of `atanpi_cr` and the neighbour test of either sign (`Mathri.F64.nbr_ab`).

    if lo ≤ word(|x|) < lo + len:
      s, L                                    s + L within ε of the function, relative (`ZNear`)
      w = a little less than half a unit of s
      [s + (L - w), s + (L + w)] if they are neighbours in one binade, else slow(x)
    else slow(x)

`slow` is the whole program before, called cold, around constants (`Mathri.Atanpi.F64.IN.Const`). The fast path needs no axiom.
-/
module

public import Mathri.Atan.F64.CR.ZFn
public import Mathri.F64.NbrIR
public import Mathri.F64.Word
public import Mathri.Atanpi.F64.IN.Const
import Mathri.Atan.F64.FnEval
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `slow`, or the ends of `P x = (s, L)` when they pass. -/
def quickInF (lo len Kw : BitVec 64) (P : Binary64 → Binary64 × Binary64)
    (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - lo).toNat < len.toNat then nbrSelS (nbrAB Kw (P x).1 (P x).1 (P x).2) (slow x)
  else slow x

/-- The program: `P` on `[|x|'s word, x's word, x]`, `S` the program of the slow path. -/
def quickInIR (lo len Kw : BitVec 64) (P : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) 
    (S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word len)) true)
    -- [L, s, ax, ux, x], then [hi, lo, w, L, s, ax, ux, x]
    (.unpack (names := ["s", "L"]) P (nbrABIR Kw (.succ .zero) (.succ .zero) .zero (S (v# 7))))
    (S (v# 2))))

/-- The pair of a kernel with the sign of `x`, whose word is variable 2 of the kernel's scope. -/
def sgnPairIR {Γ : List Ty} {t s : Ty} (k : Exp (t :: s :: .u64 :: Γ) (.tup [.f64, .f64])) :
    Exp (t :: s :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["s", "L"]) k (.tcons (a64SgnIR (v# 1) (v# 4)) (.tcons (a64SgnIR (v# 0) (v# 4)) .tnil))

theorem sgnPairIR_eval {Γ : List Ty} {t s : Ty} (pool : Nat → Binary32)
    {k : Exp (t :: s :: .u64 :: Γ) (.tup [.f64, .f64])} {a : t.denote} {b : s.denote} {x : Binary64}
    {ρ : Env Γ} {S L : Binary64}
    (hk : k.evalP pool (.cons a (.cons b (.cons (bits64 x) ρ))) = (S, L, ())) :
    (sgnPairIR k).evalP pool (.cons a (.cons b (.cons (bits64 x) ρ))) =
      (a64Sgn S x, a64Sgn L x, ()) := by
  unfold sgnPairIR
  simp only [Exp.evalP, hk]
  rfl

theorem quickInIR_run {lo len Kw : BitVec 64} {P : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {p : Binary64 → Binary64 × Binary64} {S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])}
    {slow : Binary64 → Binary64 × Binary64} (hs : Rest64 S slow) (name : String)
    (hP : ∀ x : Binary64, P.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = ((p x).1, (p x).2, ())) :
    (⟨name, quickInIR lo len Kw P S⟩ : Fn1DI).run = quickInF lo len Kw p slow := by
  funext x
  have key : (quickInIR lo len Kw P S).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = ((quickInF lo len Kw p slow x).1, (quickInF lo len Kw p slow x).2, ()) := by
    unfold quickInIR quickInF
    rw [a64let_eval, a64let_eval]
    by_cases h : (absW x - lo).toNat < len.toNat
    · rw [ite_eq_left h]
      refine (a64ite_T _ ?_).trans ?_
      · exact decide_eq_true h
      · change (nbrABIR _ _ _ _ _).evalP _ (Env.pushT (P.evalP _ (.cons (absW x)
          (.cons (bits64 x) (.cons x .nil)))) _) = _
        rw [hP]
        exact nbrABIR_eval (z := slow x) Kw _ _ _ _ (fun a b c => hs _ _ _ rfl)
    · rw [ite_eq_right h]
      refine (a64ite_F _ ?_).trans ?_
      · exact decide_eq_false h
      · exact hs _ _ _ rfl
  unfold Fn1DI.run Exp.eval
  dsimp only
  rw [key]

/-! ## The promise -/

/-- **The ends of a kernel value** near `f` enclose strictly when they pass. -/
theorem znear_encl {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {s L : Binary64} {f eps lam : ℝ} (h : ZNear eps s L f)
    (hl : |val L| ≤ lam * |f|) (hl0 : 0 ≤ lam) (he0 : 0 ≤ eps)
    (he : 102 / 100 * eps + 102 / 100 / 2 ^ 53 * lam + 1 / 2 ^ 100 ≤ (D : ℝ) / 2 ^ 107)
    (hl1 : lam ≤ 1 / 4) (he1 : eps ≤ 1 / 2 ^ 20)
    (ht : nbrOKS (nbrAB K s s L).1 (nbrAB K s s L).2) :
    EnclX (nbrAB K s s L).1 (nbrAB K s s L).2 f := by
  obtain ⟨fs, fL, hE, hL, h0, h1⟩ := h
  have hf0 := abs_nonneg f
  have hE1 := mul_le_mul_of_nonneg_right he1 hf0
  have k1 : |f| * (99 / 100) ≤ |val s| := by
    have e : f = val s + (val L - (val s + val L - f)) := by ring
    have t1 := abs_add_le (val s) (val L - (val s + val L - f))
    have t2 := abs_sub (val L) (val s + val L - f)
    rw [← e] at t1
    linarith only [t1, t2, hE, hE1, hL, hf0]
  have k2 : |val s| ≤ |f| * 2 := by
    have e : val s = f + ((val s + val L - f) - val L) := by ring
    have t1 := abs_add_le f ((val s + val L - f) - val L)
    have t2 := abs_sub (val s + val L - f) (val L)
    rw [← e] at t1
    linarith only [t1, t2, hE, hE1, hL, hf0]
  have hs0 := abs_nonneg (val s)
  have b1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 190 := by
      rw [show (1 : ℝ) / 2 ^ 190 = 2 ^ (-190 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by linarith only [k1, h0])
  have b2 : |val s| ≤ 2 ^ (1001 : ℤ) := by
    have : (2 : ℝ) ^ (13 : ℤ) ≤ 2 ^ (1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num; linarith only [k2, h1]) this
  refine nbr_ab hK hD0 hD (κ := 102 / 100 * lam) (ε := 102 / 100 * eps) fs fs fL b1
    (by linarith only [hs0]) b2 (by linarith only [hl1]) ?_ ?_ ?_ ht
  · have := mul_le_mul_of_nonneg_left k1 hl0
    linarith only [hl, this, mul_nonneg hl0 hf0]
  · have := mul_le_mul_of_nonneg_left k1 he0
    linarith only [hE, this, mul_nonneg he0 hf0]
  · refine mul_le_mul_of_nonneg_right ?_ hs0
    refine le_trans ?_ he
    linarith only [hl0]

/-- The sign of `x` on a kernel value near `f`. -/
theorem znear_sgn {eps : ℝ} {s L x : Binary64} {f : ℝ} (h : ZNear eps s L f) :
    ZNear eps (a64Sgn s x) (a64Sgn L x)
      ((if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) * f) := by
  obtain ⟨fs, fL, hE, hL, h0, h1⟩ := h
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · rw [one_mul]; exact ⟨fs, fL, hE, hL, h0, h1⟩
  · refine ⟨neg_fin fs, neg_fin fL, ?_, ?_, ?_, ?_⟩ <;>
      rw [neg_one_mul, abs_neg] <;> try rw [val_neg fL]
    · rw [val_neg fs, show -val s + -val L - -f = -(val s + val L - f) by ring, abs_neg]; exact hE
    · rw [abs_neg]; exact hL
    · exact h0
    · exact h1

/-- The sign does not change the size. -/
theorem abs_sgn {L x : Binary64} (fL : Fin64 L) : |val (a64Sgn L x)| = |val L| := by
  rw [sp64_sgn]
  split_ifs
  · rfl
  · rw [val_neg fL, abs_neg]

/-- Outside the range, `slow`. -/
theorem quickInF_out {lo len : BitVec 64} (Kw : BitVec 64) (P slow : Binary64 → Binary64 × Binary64)
    {x : Binary64} (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (h : ¬ (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat)) :
    quickInF lo len Kw P slow x = slow x := by
  unfold quickInF
  refine ite_eq_right (fun hc => h ?_)
  rw [BitVec.toNat_sub, sp64_absW] at hc
  have := lo.isLt
  omega

/-- **An input**: the kernel near `f` on the range, a slow path that encloses `f`. -/
theorem quickInF_encl {lo len K : BitVec 64} {P slow : Binary64 → Binary64 × Binary64} {x : Binary64}
    {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D) (hD : D ≤ 2 ^ 51) {f eps lam : ℝ}
    (he0 : 0 ≤ eps) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1 / 4)
    (he : 102 / 100 * eps + 102 / 100 / 2 ^ 53 * lam + 1 / 2 ^ 100 ≤ (D : ℝ) / 2 ^ 107)
    (he1 : eps ≤ 1 / 2 ^ 20) (hl : lo.toNat + len.toNat ≤ 2 ^ 63)
    (hP : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat →
        ZNear eps (P x).1 (P x).2 f ∧ |val (P x).2| ≤ lam * |f|)
    (hs : EnclX (slow x).1 (slow x).2 f) :
    EnclX (quickInF lo len K P slow x).1 (quickInF lo len K P slow x).2 f := by
  by_cases h : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat + len.toNat
  · unfold quickInF
    rw [ite_eq_left (by rw [BitVec.toNat_sub, sp64_absW]; have := lo.isLt; omega)]
    exact nbrSelS_enclX (znear_encl hK hD0 hD (hP h.1 h.2).1 (hP h.1 h.2).2 hl0 he0 he hl1 he1) hs
  · rw [quickInF_out K P slow hl h]; exact hs

end Mathri.Atanpi
