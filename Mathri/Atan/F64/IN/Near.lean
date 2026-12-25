/-
The binary64 `atan_in`, `asin_in` and `acos_in` with a fast path: the first stages of `mathri_atan_cr`
(`Mathri.Atan.a64KZ`), `mathri_asin_cr` and `mathri_acos_cr` (`asinRkK`, `acosRkK`), which give `f(x)` as
`s + L` with a small `L`, and the neighbour test of either sign (`Mathri.F64.NbrS`):

    s, L with the sign of x (atan, asin)
    w = a little less than half a unit of s
    [s + (L - w), s + (L + w)] if they are adjacent in one binade, else slow(x)

`slow` is a whole interval version, called cold: for the rejected inputs (2 to 3% of those of `asin` and
`acos`, 0.9% of `atan`'s) and those outside the first stage's range. The fast path needs no axiom.
-/
module

public import Mathri.Atan.F64.CR.ZSpec
public import Mathri.Atan.F64.CR.RowSpec
public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
public import Mathri.IR.Cold
import Mathri.Atan.F64.CR.ZKerF
import Mathri.Atan.F64.FnEval
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 74/2^13` (`atan`), `237/2^13` (`asin`) and `155/2^13` (`acos`). -/
def wNbrAt : BitVec 64 := 0x03504a0000000000#64
def wNbrAs : BitVec 64 := 0x0350ed0000000000#64
def wNbrAc : BitVec 64 := 0x03509b0000000000#64

/-! ## The models -/

/-- The ends of `s + L`, or `z`. -/
def znSel (K : BitVec 64) (k z : Binary64 × Binary64) : Binary64 × Binary64 :=
  nbrSelS (nbrAB K k.1 k.1 k.2) z

/-- `s` and `L` with the sign of `x`. -/
def znSgn (k : Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 := (a64Sgn k.1 x, a64Sgn k.2 x)

/-- `atan_in`: `slow` for the inputs the test rejects, `out` for those outside the first stage's range. -/
def atanZInF (W : A64CRWords) (slow out : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000 then
    if (absW x).toNat < 0x3f70200000000000 then
      znSel wNbrAt (znSgn (a64KZ0 W (d64 (absW x).toNat)) x) (slow x)
    else znSel wNbrAt (znSgn (a64KZ W F64.XData.Th F64.XData.Tl (d64 (absW x).toNat)) x) (slow x)
  else out x

def asinRkInF (W : RkW) (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000 then
    znSel wNbrAs (znSgn (asinRkK W (d64 (absW x).toNat)) x) (slow x)
  else slow x

def acosRkInF (W : RkW) (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000 then
    znSel wNbrAc (acosRkK W (d64 (absW x).toNat) x) (slow x)
  else slow x

/-! ## The programs -/

/-- The sign and the test on `[L, s, a, ax, ux, x]`. -/
def znSgnIR (K : BitVec 64) (slow : Fn1DI) (cold : String) :
    Exp [.f64, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [s', L, s, a, …], then [L', s', L, s, a, …]
  .note (.rem "\nThe sign of x, then the two neighbours of s + L; where it is too close to one of them
      to tell, the slow path.") <|
  .let_ "sp" (a64SgnIR (v# 1) (v# 4))
  (.let_ "Lp" (a64SgnIR (v# 1) (v# 5)) (nbrABIR K (.succ .zero) (.succ .zero) .zero (slow.cold cold (v# 10))))

/-- `atan_in`, with `out` on `[ax, ux, x]` outside the first stage's range. -/
def atanZInFn (W : A64CRWords) (slow : Fn1DI) (out : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (cold name : String) : Fn1DI :=
  -- [ux, x], then [ax, ux, x], then [a, ax, ux, x]
  ⟨name, .note (.rem "2^-27 <= |x| < 255: the first stage of cr on a = |x|.") <|
   .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e40000000000000#64))
      (.word 0x022fe00000000000#64)) true)
    (.ite (.expect (.ult (v# 0) (.word 0x3f70200000000000#64)) false)
      (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (a64KZ0IR W) (znSgnIR wNbrAt slow cold)))
      (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (a64KZIR W F64.XData.Th F64.XData.Tl)
        (znSgnIR wNbrAt slow cold))))
    out))⟩

/-- `asin_in`. -/
def asinRkInFn (W : RkW) (slow : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, .note (.rem "2^-26 <= |x| < 1: the first stage of cr on a = |x|.") <|
   .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64))
      (.word 0x01a0000000000000#64)) true)
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["s", "L"]) (asinRkIRK W) (znSgnIR wNbrAs slow cold)))
    (slow.cold cold (v# 2))))⟩

/-- `acos_in`. -/
def acosRkInFn (W : RkW) (slow : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, .note (.rem "2^-55 <= |x| < 1: the first stage of cr.") <|
   .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c80000000000000#64))
      (.word 0x0370000000000000#64)) true)
    -- [x, ax, ux, x], then [a, x, ax, ux, x], then [L, s, a, x, ax, ux, x]
    (.let_ "x" (v# 2) (.let_ "a" (.ofBits64 (v# 1)) (.unpack (names := ["s", "L"]) (acosRkIRK W)
      (nbrABIR wNbrAc (.succ .zero) (.succ .zero) .zero (slow.cold cold (v# 9))))))
    (slow.cold cold (v# 2))))⟩

/-! ## The programs compute the models -/

theorem znSgnIR_eval (K : BitVec 64) (slow : Fn1DI) (cold : String) (L s a : Binary64)
    (ax : BitVec 64) (x : Binary64) :
    (znSgnIR K slow cold).evalP a64XPool
      (.cons L (.cons s (.cons a (.cons ax (.cons (bits64 x) (.cons x .nil)))))) =
      ((znSel K (znSgn (s, L) x) (slow.run x)).1, (znSel K (znSgn (s, L) x) (slow.run x)).2, ()) := by
  unfold znSgnIR
  exact nbrABIR_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64])
    (slow := slow.cold cold (v# 10)) (z := slow.run x) K (.succ .zero) (.succ .zero) .zero
    (.cons (a64Sgn L x) (.cons (a64Sgn s x)
      (.cons L (.cons s (.cons a (.cons ax (.cons (bits64 x) (.cons x .nil))))))))
    (fun a b c => rfl)

theorem unpack2 {Γ : List Ty} {t : Ty} {nms : List String} {c : Exp Γ (.tup [.f64, .f64])}
    (b : Exp (.f64 :: .f64 :: Γ) t) {ρ : Env Γ} {s L : Binary64} (h : c.evalP a64XPool ρ = (s, L, ())) :
    (Exp.unpack c b nms).evalP a64XPool ρ = b.evalP a64XPool (.cons L (.cons s ρ)) := by
  exact congrArg (fun r : Binary64 × Binary64 × Unit => b.evalP a64XPool (.cons r.2.1 (.cons r.1 ρ))) h

theorem atanZInFn_run (W : A64CRWords) (slow : Fn1DI) {out : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {outF : Binary64 → Binary64 × Binary64} (cold name : String)
    (ho : ∀ x, out.evalP a64XPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((outF x).1, (outF x).2, ())) :
    (atanZInFn W slow out cold name).run = atanZInF W slow.run outF := by
  funext x
  have e : (atanZInFn W slow out cold name).body.evalP a64XPool (.cons x .nil) =
      ((atanZInF W slow.run outF x).1, (atanZInF W slow.run outF x).2, ()) := by
    unfold atanZInFn atanZInF
    dsimp only
    rw [a64note_eval, a64let_eval, a64let_eval]
    by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
    · rw [ite_eq_left h]
      refine (a64ite_T _ (by exact decide_eq_true h)).trans ?_
      by_cases h2 : (absW x).toNat < 0x3f70200000000000
      · rw [ite_eq_left h2]
        refine (a64ite_T _ (by exact decide_eq_true h2)).trans ?_
        rw [a64let_eval]
        exact (unpack2 _ (a64KZ0IR_eval _ W _ _)).trans (znSgnIR_eval _ _ _ _ _ _ _ x)
      · rw [ite_eq_right h2]
        refine (a64ite_F _ (by exact decide_eq_false h2)).trans ?_
        rw [a64let_eval]
        exact (unpack2 _ (a64KZIR_eval _ W _ _ _ _)).trans (znSgnIR_eval _ _ _ _ _ _ _ x)
    · rw [ite_eq_right h]
      exact (a64ite_F _ (by exact decide_eq_false h)).trans (ho x)
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) e

theorem asinRkInFn_run (W : RkW) (slow : Fn1DI) (cold name : String) :
    (asinRkInFn W slow cold name).run = asinRkInF W slow.run := by
  funext x
  have e : (asinRkInFn W slow cold name).body.evalP a64XPool (.cons x .nil) =
      ((asinRkInF W slow.run x).1, (asinRkInF W slow.run x).2, ()) := by
    unfold asinRkInFn asinRkInF
    dsimp only
    rw [a64note_eval, a64let_eval, a64let_eval]
    by_cases h : (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000
    · rw [ite_eq_left h]
      refine (a64ite_T _ (by exact decide_eq_true h)).trans ?_
      rw [a64let_eval]
      exact (unpack2 _ (asinRkIRK_eval W _ _)).trans (znSgnIR_eval _ _ _ _ _ _ _ x)
    · rw [ite_eq_right h]
      exact (a64ite_F _ (by exact decide_eq_false h)).trans rfl
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) e

theorem acosRkInFn_run (W : RkW) (slow : Fn1DI) (cold name : String) :
    (acosRkInFn W slow cold name).run = acosRkInF W slow.run := by
  funext x
  have e : (acosRkInFn W slow cold name).body.evalP a64XPool (.cons x .nil) =
      ((acosRkInF W slow.run x).1, (acosRkInF W slow.run x).2, ()) := by
    unfold acosRkInFn acosRkInF
    dsimp only
    rw [a64note_eval, a64let_eval, a64let_eval]
    by_cases h : (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000
    · rw [ite_eq_left h]
      refine (a64ite_T _ (by exact decide_eq_true h)).trans ?_
      rw [a64let_eval, a64let_eval]
      refine (unpack2 _ (acosRkIRK_eval W _ x _)).trans ?_
      exact nbrABIR_eval (z := slow.run x) wNbrAc (.succ .zero) (.succ .zero) .zero _ (fun a b c => rfl)
    · rw [ite_eq_right h]
      exact (a64ite_F _ (by exact decide_eq_false h)).trans rfl
  exact congrArg (fun r : Binary64 × Binary64 × Unit => (r.1, r.2.1)) e

/-! ## The enclosures -/

/-- **A first stage** within `eps` encloses, where the test accepts. -/
theorem zn_encl {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {eps f : ℝ} {k z : Binary64 × Binary64} (h : ZNear eps k.1 k.2 f) (h0 : 0 ≤ eps)
    (h1 : eps ≤ 1 / 2 ^ 55) (he : 1005 / 1000 * (eps + 1 / 2 ^ 61) + 1 / 2 ^ 100 ≤ (D : ℝ) / 2 ^ 107)
    (hz : EnclX z.1 z.2 f) : EnclX (znSel K k z).1 (znSel K k z).2 f := by
  obtain ⟨fs, fL, hE, hL, hf0, hf1⟩ := h
  have hfa := abs_nonneg f
  have e1 : |val k.1 + val k.2 - f| ≤ |f| / 2 ^ 55 :=
    hE.trans (by have := mul_le_mul_of_nonneg_right h1 hfa; linarith only [this])
  have t1 := abs_sub_abs_le_abs_sub f (f - val k.1)
  have t2 := abs_sub (val k.1 + val k.2 - f) (val k.2)
  rw [show val k.1 + val k.2 - f - val k.2 = -(f - val k.1) by ring, abs_neg] at t2
  rw [sub_sub_cancel] at t1
  have t3 := abs_sub_abs_le_abs_sub (val k.1) (val k.1 - f)
  rw [sub_sub_cancel, abs_sub_comm (val k.1) f] at t3
  -- `|f| ≤ 1.005·|s|`
  have hfs : |f| ≤ 1005 / 1000 * |val k.1| := by linarith only [t1, t2, e1, hL, hfa]
  have hs0 : 1 / 2 ^ 181 ≤ |val k.1| := by linarith only [hfs, hf0]
  have hsa : 0 ≤ |val k.1| := abs_nonneg _
  refine nbrSelS_enclX (fun hn => ?_) hz
  refine nbr_ab (Y := f) (ε := 1005 / 1000 * eps) (κ := 1005 / 1000 / 2 ^ 8) hK hD0 hD fs fs fL ?_
    (by linarith only [hsa]) ?_ (by norm_num) ?_ ?_ ?_ hn
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -181)) ?_
    rw [zpow_neg, ← one_div]; exact_mod_cast hs0
  · have : (2 : ℝ) ^ (13 : ℤ) ≤ 2 ^ (1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this hf1 ⊢
    linarith only [this, t3, t2, e1, hL, hf1]
  · linarith only [hL, hfs]
  · refine hE.trans ?_
    have := mul_le_mul_of_nonneg_left hfs h0
    linarith only [this]
  · refine mul_le_mul_of_nonneg_right ?_ hsa
    linarith only [he]

/-- The sign of `x` on a first stage of an odd function. -/
theorem zn_sgn {g : ℝ → ℝ} (hg : ∀ t, g (-t) = -g t) {eps : ℝ} {k : Binary64 × Binary64} {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h : ZNear eps k.1 k.2 (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    ZNear eps (znSgn k x).1 (znSgn k x).2 (g (val x)) := by
  obtain ⟨fs, fL, hE, hL, hf0, hf1⟩ := h
  have hv := val_word hx hn
  unfold znSgn
  rw [sp64_sgn, sp64_sgn]
  split_ifs with hs
  · rw [ite_eq_left hs, one_mul] at hv
    rw [hv]; exact ⟨fs, fL, hE, hL, hf0, hf1⟩
  · rw [ite_eq_right hs, neg_one_mul] at hv
    rw [hv, hg]
    refine ⟨neg_fin fs, neg_fin fL, ?_, ?_, ?_, ?_⟩ <;> simp only [val_neg fs, val_neg fL, abs_neg]
    · rw [← abs_neg]; refine le_trans (le_of_eq (congrArg _ ?_)) hE; ring
    · exact hL
    · exact hf0
    · exact hf1

/-- **`atan_in` with the fast path**, given a slow path and a program outside the range
that enclose. -/
theorem atanZIn_spec {W : A64CRWords} (hI : A64CRInst W) {slow out : Binary64 → Binary64 × Binary64}
    (hS : AtanSpec64In slow) (hO : AtanSpec64In out) : AtanSpec64In (atanZInF W slow out) := by
  have hr := hS.1
  obtain ⟨ho, h1, h2, h3, h4⟩ := hO
  have off : ∀ x : Binary64, ¬ (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x406fe00000000000) → atanZInF W slow out x = out x :=
    fun x hx => ite_eq_right_of_eq_false _ _ (eq_false (fun h => hx (z_range h)))
  have hK : wNbrAt.toNat = 53 * 2 ^ 52 + 74 * 2 ^ 40 := by decide
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanZInF
    by_cases h : (absW x - 0x3e40000000000000#64).toNat < 0x022fe00000000000
    · rw [ite_eq_left h]
      obtain ⟨hlo, hhi⟩ := z_range h
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      have ha0 : 1 / 2 ^ 27 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_at]; exact sp64_le (by norm_num) (by omega)
      by_cases h5 : (absW x).toNat < 0x3f70200000000000
      · rw [ite_eq_left h5]
        rw [sp64_absW] at h5
        have hk := a64KZ0_spec hI fa (by rw [va]; linarith only [ha0]) (by
          rw [va]
          refine (wordAbs_lt (c := 0x3f70200000000000) hn h5).le.trans ?_
          unfold wordAbs; norm_num)
        rw [va] at hk
        exact zn_encl hK (by norm_num) (by norm_num) (zn_sgn Real.arctan_neg hx hn hk) (by norm_num)
          (by norm_num) (by norm_num) (hr x hx)
      · rw [ite_eq_right h5]
        rw [sp64_absW] at h5
        have hk := a64KZ_spec hI fa (by rw [va]; linarith only [ha0])
          (by rw [sp64_bits, ta]; exact h5) (by rw [sp64_bits, ta]; exact hhi)
        rw [va] at hk
        exact zn_encl hK (by norm_num) (by norm_num) (zn_sgn Real.arctan_neg hx hn hk) (by norm_num)
          (by norm_num) (by norm_num) (hr x hx)
    · rw [ite_eq_right h]; exact ho x hx
  · rw [off _ (by rw [sp64_inf_val]; omega)]; exact h1
  · rw [off _ (by rw [sp64_ninf_val]; omega)]; exact h2
  · rw [off x (by have := sp64_nan_word hx; omega)]; exact h3 x hx
  · rw [off x (by rw [sp64_zero hx h0]; omega)]; exact h4 x hx h0

/-- **`asin_in` with the fast path**, given a slow path that encloses. -/
theorem asinRkIn_spec {W : RkW} (hI : RkInst W 1) {slow : Binary64 → Binary64 × Binary64}
    (hS : AsinSpec64In slow) : AsinSpec64In (asinRkInF W slow) := by
  obtain ⟨hr, h1, h2⟩ := hS
  have out : ∀ x : Binary64, ¬ (0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) → asinRkInF W slow x = slow x :=
    fun x hx => ite_eq_right_of_eq_false _ _ (eq_false fun h => hx
      (rk_range (lo := 0x3e50000000000000) (n := 0x01a0000000000000) (by norm_num) (by norm_num) h))
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinRkInF
    by_cases h : (absW x - 0x3e50000000000000#64).toNat < 0x01a0000000000000
    · rw [ite_eq_left h]
      obtain ⟨hlo, hhi⟩ := rk_range (lo := 0x3e50000000000000) (n := 0x01a0000000000000)
        (by norm_num) (by norm_num) h
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      have hk := asinRkK_near hI fa (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
        (by rw [va, ← sp64_wa_one]; exact sp64_lt hn hhi)
      rw [va, one_mul] at hk
      exact zn_encl (D := 237 * 2 ^ 40) (by decide) (by norm_num) (by norm_num)
        (zn_sgn Real.arcsin_neg hx hn hk) (by norm_num) (by norm_num) (by norm_num) (hr x hx hx1)
    · rw [ite_eq_right h]; exact hr x hx hx1
  · rw [out x fun h => hx (sp64_dom (by unfold wOne64; omega))]; exact h1 x hx
  · rw [out x (by rw [sp64_zero hx h0]; omega)]; exact h2 x hx h0

/-- **`acos_in` with the fast path**, given a slow path that encloses. -/
theorem acosRkIn_spec {W : RkW} (hI : RkInst W 1) {slow : Binary64 → Binary64 × Binary64}
    (hS : AcosSpec64In slow) : AcosSpec64In (acosRkInF W slow) := by
  obtain ⟨hr, h1⟩ := hS
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · unfold acosRkInF
    by_cases h : (absW x - 0x3c80000000000000#64).toNat < 0x0370000000000000
    · rw [ite_eq_left h]
      obtain ⟨hlo, hhi⟩ := rk_range (lo := 0x3c80000000000000) (n := 0x0370000000000000)
        (by norm_num) (by norm_num) h
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      have hk := acosRkK_near hI fa hx (by rw [va]; exact hxa) (by rw [va]; exact wordAbs_pos _)
        (by rw [va, ← sp64_wa_one]; exact sp64_lt hn hhi)
      rw [one_mul] at hk
      exact zn_encl (D := 155 * 2 ^ 40) (by decide) (by norm_num) (by norm_num) hk (by norm_num)
        (by norm_num) (by norm_num) (hr x hx hx1)
    · rw [ite_eq_right h]; exact hr x hx hx1
  · have out : acosRkInF W slow x = slow x := ite_eq_right_of_eq_false _ _ (eq_false fun h => by
      obtain ⟨-, hhi⟩ := rk_range (lo := 0x3c80000000000000) (n := 0x0370000000000000)
        (by norm_num) (by norm_num) h
      exact hx (sp64_dom (by unfold wOne64; omega)))
    rw [out]; exact h1 x hx

end Mathri.Atan
