/-
The binary64 `log_in`, `log2_in` and `log10_in` with a fast path: the kernel of the first stage of the
correctly rounded functions (`Mathri.Log.lfCore`) and the neighbour test (`Mathri.F64.NbrS`).

    if x is positive and normal
      h, l                                     h + l close to log_b x (`lfCore_near`)
      w  = 2^i·(1 - 2^-13) - cE·2^-53·v²       2^i half a unit of h
      lo = h + (l - w);  hi = h + (l + w)
      [lo, hi] if they are adjacent, with one sign and exponent, else slow(x)
    else the special results, or slow(x) if x is subnormal and positive

The error of the kernel is at most `cE·2^-53·v² + 2^-70·|h|`, the width of `cr`'s rounding test. Its
part in `v²`, which matters near `1`, is taken off `w`; the constant `2^-13` covers the rest. So the test
fails on about `2^-12` of the inputs and those where `cr`'s would. `slow` is a whole interval version,
called cold; the special inputs are in line, as a cold function runs lane by lane in SPMD code. The
fast path needs no axiom; the exact results (`1`, the powers of the base) fail the
test.
-/
module

public import Mathri.Log.F64.CR.FastKer
public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.CR.FastSpec
public import Mathri.F64.NbrIR
public import Mathri.IR.Cold
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Log

open Mathri.Log.LFN Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 2^-13`. -/
def wNbrLf : BitVec 64 := 0x0350010000000000#64

/-! ## The Lean model -/

/-- `w`, from the `h` and the `v²` of the kernel. -/
noncomputable def lfInW (P : LFWords) (v2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-v2) (d64 P.cE) (nbrHalf wNbrLf h)

/-- The ends. -/
noncomputable def lfInEnds (e : Bool) (P : LFWords) (x : Binary64) : Binary64 × Binary64 :=
  ((lfCore e P x).1 + ((lfCore e P x).2 - lfInW P (lfV P x * lfV P x) (lfCore e P x).1),
    (lfCore e P x).1 + ((lfCore e P x).2 + lfInW P (lfV P x * lfV P x) (lfCore e P x).1))

/-- The whole function. -/
noncomputable def lfInQF (e : Bool) (P : LFWords) (slow : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat then
    nbrSelS (lfInEnds e P x) (slow x)
  else slow x

/-- Off the positive normal numbers: `g` on the positive subnormal ones, else the special results. -/
def lfInRest (g : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat then g x
  else (l64Shell (fun x => x) x, l64Shell (fun x => x) x)

/-! ## The program -/

/-- `lfInRest`, on `[x]`, `g` printed as the cold function `cold`. -/
def lfInRestIR (g : Fn1DI) (cold : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "subnormal x: the slow function; else -inf at 0, +inf at +inf, NaN") <|
  .let_ "ix" (.bits64 (v# 0))
    (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (g.cold cold (v# 1))
      (.let_ "y" (.ofBits64 (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
          (.word 0xfff0000000000000#64)
          (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.word 0x7ff0000000000000#64)
            (.word 0x7ff8000000000000#64))))
        (.tcons (v# 0) (.tcons (v# 0) .tnil))))

/-- The ends from `[l, v2, h, …]`, with `slow` in the context `[hi, lo, w, l, v2, h, …]`. -/
def lfInEndIR (P : LFWords) {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
    (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "\nlo, hi = h + (l -+ w), w about half an ulp of h less the error of h + l") <|
  -- w: [l, v2, h, …]
  .let_ "w" (.fma64 (.neg64 (v# 1)) (.f64 P.cE) (nbrHalfIR wNbrLf (v# 2)))
  -- lo: [w, l, v2, h, …]
  (.let_ "lo" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
  -- hi: [lo, w, l, v2, h, …]
  (.let_ "hi" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
    (nbrEndSIR slow)))

theorem lfInEndIR_eval (P : LFWords) {Γ : List Ty}
    {slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
    (l v2 h : Binary64) (ρ : Env Γ) {z : Binary64 × Binary64}
    (hz : ∀ a b c, slow.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons l (.cons v2 (.cons h ρ)))))) = (z.1, z.2, ())) :
    (lfInEndIR P slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons v2 (.cons h ρ))) =
      ((nbrSelS (h + (l - lfInW P v2 h), h + (l + lfInW P v2 h)) z).1,
        (nbrSelS (h + (l - lfInW P v2 h), h + (l + lfInW P v2 h)) z).2, ()) := by
  simp only [lfInEndIR, nbrHalfIR, nbrEndSIR, Exp.evalP, Env.get, decide_eq_true_eq, hz]
  unfold nbrSelS lfInW nbrOKS nbrHalf
  dsimp only
  split_ifs <;> rfl

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def lfInQFn (e : Bool) (P : LFWords) (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, .note (.rem "Fast path on positive normal x") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreIR e P (lfInEndIR P (g.cold cold (v# 18)))) (lfInRestIR g cold)⟩

/-- For the kernel, which would unfold `p` in an `rfl`. -/
private theorem pair_eta (p : Binary64 × Binary64) : ((p.1, p.2, ()).1, (p.1, p.2, ()).2.1) = p := rfl

theorem lfInRestIR_eval (g : Fn1DI) (cold : String) (x : Binary64) :
    (lfInRestIR g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lfInRest g.run x).1, (lfInRest g.run x).2, ()) := by
  unfold lfInRestIR lfInRest l64Shell
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, Fn1DI.cold_eval]
  split_ifs <;> rfl

/-- The whole function: `lfInQF` with `lfInRest` where the fast path does not apply. -/
noncomputable def lfInF (e : Bool) (P : LFWords) (g : Binary64 → Binary64 × Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat then lfInQF e P g x
  else lfInRest g x

theorem lfInQFn_run (e : Bool) (P : LFWords) (g : Fn1DI) (cold name : String) (x : Binary64) :
    (lfInQFn e P g cold name).run x = lfInF e P g.run x := by
  have h0 : (lfInQFn e P g cold name).run x =
      (((lfInQFn e P g cold name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((lfInQFn e P g cold name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil)).2.1) := rfl
  rw [h0]
  unfold lfInQFn lfInF lfInQF
  simp only [Exp.evalP, lfCoreIR_eval, Env.get, decide_eq_true_eq]
  split_ifs with hc
  · rw [lfInEndIR_eval (z := g.run x) P _ _ _ _ (fun a b c => by
      rw [Fn1DI.cold_eval]; simp only [Exp.evalP, Env.get])]
    exact pair_eta _
  · rw [lfInRestIR_eval]

/-! ## The error -/

/-- At `x = 1` the test fails. -/
noncomputable def lfInOneOK (e : Bool) (P : LFWords) : Bool :=
  !decide (nbrOKS (lfInEnds e P (d64 wOne64)).1 (lfInEnds e P (d64 wOne64)).2)

/-- The width against the error, on real numbers: `U = 2^i`, `q = cE·2^-53·v²`. -/
private theorem in_width {U H M l q w δ δ' : ℝ} (hM0 : 1 / 2 ^ 60 ≤ M) (hM : M * (1 - 1 / 2 ^ 50) ≤ H)
    (hU2 : H < U * 2 ^ 54) (hq0 : 0 ≤ q) (hq : q ≤ M / 9 / 2 ^ 53)
    (hw : |w - (-q + U * (1 - 1 / 2 ^ 13))| ≤ |-q + U * (1 - 1 / 2 ^ 13)| / 2 ^ 51 + 1 / 2 ^ 198)
    (hδ : δ + (l + (q + H / 2 ^ 70)) / 2 ^ 53 + 1 / 2 ^ 200 ≤ q + H / 2 ^ 70)
    (hδ' : δ' = 1 - w / U) :
    0 < U ∧ w = U * (1 - δ') ∧ δ' ≤ 1 / 4 ∧ 0 ≤ w ∧ w ≤ U ∧
      δ + ((l + w) / 2 ^ 53 + 1 / 2 ^ 200) < δ' * U := by
  have hU0 : 0 < U := by linarith only [hM0, hM, hU2]
  have hqU : q ≤ 23 / 100 * U := by linarith only [hq, hM, hU2, hU0]
  have hU3 : 1 / 2 ^ 116 ≤ U := by linarith only [hM0, hM, hU2]
  rw [abs_of_nonneg (a := -q + U * (1 - 1 / 2 ^ 13)) (by linarith only [hqU, hU0])] at hw
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have e1 : δ' * U = U - w := by rw [hδ']; field_simp
  have e2 : w = U * (1 - δ') := by linarith only [e1]
  refine ⟨hU0, e2, ?_, by linarith only [w1, hqU, hU3], by linarith only [w2, hq0, hU3], ?_⟩
  · have : δ' * U ≤ 1 / 4 * U := by rw [e1]; linarith only [w1, hqU, hU3]
    exact le_of_mul_le_mul_right this hU0
  · rw [e1]
    linarith only [hδ, w2, hU2, hU3, hq0, hqU]

/-- **The ends of a kernel** under `LFNearP`, for a `w` within two roundings of the width, enclose
strictly when they pass the test. -/
theorem lfNear_ends {E : Nat} {hd l v2 w : Binary64} {Y c δ M : ℝ} (h : LFNearP E hd l v2 Y c δ M)
    (hw : ∀ U : ℝ, Fin64 (nbrHalf wNbrLf hd) → val (nbrHalf wNbrLf hd) = U → 0 < U → U ≤ 1 →
      val v2 * (c / 2 ^ 53) ≤ U / 2 → Fin64 w ∧
        |val w - (-(val v2 * (c / 2 ^ 53)) + U)| ≤ |-(val v2 * (c / 2 ^ 53)) + U| / 2 ^ 51 + 1 / 2 ^ 198)
    (ht : nbrOKS (hd + (l - w)) (hd + (l + w))) : EnclX (hd + (l - w)) (hd + (l + w)) Y := by
  have hM0 := h.hM0
  obtain ⟨hh1, hh2⟩ := h.hh
  have hM1 := h.hM1
  have fh := h.fh
  have fl := h.fl
  have hl := h.hl
  have hq := h.hw
  have hδ := h.hδ
  have hY := h.hY
  set q := val v2 * (c / 2 ^ 53)
  have p900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fu, i, vu, i1, i2⟩ := nbrHalf_spec (K := wNbrLf) (D := 2 ^ 40) (by decide) (by norm_num)
    (by norm_num) fh (p900.trans (by linarith only [hh2, hM0]))
  have vu' : val (nbrHalf wNbrLf hd) = 2 ^ i * (1 - 1 / 2 ^ 13) := by rw [vu]; norm_num
  have hi := two_zpow_pos i
  have hU : (2 : ℝ) ^ i ≤ 1 := by linarith only [i1, hh1, hM1]
  -- `w`
  have hi13 : (0 : ℝ) < 2 ^ i * (1 - 1 / 2 ^ 13) := by linarith only [hi]
  obtain ⟨fw, rw'⟩ := hw _ fu vu' hi13 (by linarith only [hi, hU])
    (by linarith only [hq.2, hh2, i2, hM0, hi])
  obtain ⟨-, e2, d1, w0, w1, hlast⟩ := in_width hM0 hh2 i2 hq.1 hq.2 rw' hδ rfl
  have hwa : |val w| = val w := abs_of_nonneg w0
  have hl1 : |val l| ≤ 46 := by linarith only [hl, hM1]
  -- the two sums
  have s1 : |val l - val w| ≤ |val l| + val w := by
    have := abs_sub (val l) (val w); rwa [hwa] at this
  have s2 : |val l + val w| ≤ |val l| + val w := by
    have := abs_add_le (val l) (val w); rwa [hwa] at this
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 12 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  obtain ⟨g1, v1⟩ := sub_ok fl fw (big (s1.trans (by linarith only [hl1, w1, hU])))
  obtain ⟨g2, v2'⟩ := add_ok fl fw (big (s2.trans (by linarith only [hl1, w1, hU])))
  have r1 := rn_err (val l - val w)
  have r2 := rn_err (val l + val w)
  rw [← v1] at r1
  rw [← v2'] at r2
  have t1 : |val (l - w)| ≤ |val l| + val w + (|val l| + val w) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (l - w)) (val l - val w); linarith only [this, r1, s1]
  have t2 : |val (l + w)| ≤ |val l| + val w + (|val l| + val w) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (l + w)) (val l + val w); linarith only [this, r2, s2]
  have hh3 : |val hd| ≤ 1102 := by linarith only [hh1, hM1]
  obtain ⟨k1, u1⟩ := add_ok fh g1 (big ((abs_add_le _ _).trans (by
    linarith only [t1, hl1, w1, hU, hh3])))
  obtain ⟨k2, u2⟩ := add_ok fh g2 (big ((abs_add_le _ _).trans (by
    linarith only [t2, hl1, w1, hU, hh3])))
  refine (nbrS_core (δ := 1 - val w / 2 ^ i) (V := val hd + val l) (w := val w) (e := δ)
    (ε := (|val l| + val w) / 2 ^ 53 + 1 / 2 ^ 200) (i := i) k1 k2 ?_ ht u1 u2 ?_ ?_ e2 d1 hY
    hlast).1
  · have r3 := rn_err (val hd + val (l - w))
    rw [← u1] at r3
    have b1 := abs_sub_abs_le_abs_sub (val hd) (-val (l - w))
    rw [abs_neg, sub_neg_eq_add] at b1
    have b2 := abs_sub_abs_le_abs_sub (val hd + val (l - w)) (val (hd + (l - w)))
    rw [abs_sub_comm (val hd + _)] at b2
    have b3 := abs_add_le (val hd) (val (l - w))
    have p1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-900 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine (p1022.trans p900).trans ?_
    linarith only [r3, b1, b2, b3, t1, hl, w1, i1, hh1, hh2, hM0]
  · rw [show val hd + val (l - w) - (val hd + val l - val w) = val (l - w) - (val l - val w) by ring]
    linarith only [r1, s1]
  · rw [show val hd + val (l + w) - (val hd + val l + val w) = val (l + w) - (val l + val w) by ring]
    linarith only [r2, s2]

/-- **The ends enclose strictly** when they pass the test, on every normal `x`. -/
theorem lfInEnds_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L) (h1 : lfInOneOK e P = true) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (ht : nbrOKS (lfInEnds e P x).1 (lfInEnds e P x).2) :
    EnclX (lfInEnds e P x).1 (lfInEnds e P x).2 (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · rw [lf_eq_one hx hx1] at ht
    simp only [lfInOneOK, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact absurd ht h1
  obtain ⟨c, δ, M, h⟩ := lfCore_near hP he hW hx hn hx1
  refine lfNear_ends h (fun U fu vu hU0 hU1 hqU => ?_) ht
  have e0 : val (-(lfV P x * lfV P x)) * val (d64 P.cE) + val (nbrHalf wNbrLf (lfCore e P x).1) =
      -(val (lfV P x * lfV P x) * (c / 2 ^ 53)) + U := by
    rw [val_neg h.fv2, h.vE, vu]; ring
  have fw : Fin64 (lfInW P (lfV P x * lfV P x) (lfCore e P x).1) := fma_fin (neg_fin h.fv2) h.fE fu
    (big64 (by
      rw [e0, abs_le]
      constructor <;> linarith only [h.hw.1, hqU, hU0, hU1, show (1 : ℝ) ≤ 2 ^ 64 by norm_num]))
  refine ⟨fw, ?_⟩
  have := rn_err (-(val (lfV P x * lfV P x) * (c / 2 ^ 53)) + U)
  rw [← e0, ← fma_val fw, e0] at this
  exact this.trans (by linarith only [abs_nonneg (-(val (lfV P x * lfV P x) * (c / 2 ^ 53)) + U)])

/-- The test of a positive finite input. -/
private theorem l64_pos_of_test {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat) :
    Fin64 x ∧ 0 < val x := by
  have hb := (l64Test _ (toNatBits_lt64 x)).1 h
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨h1, -, h3, -⟩ := val_word_sign x hx
  exact ⟨hx, lt_of_le_of_ne (h1 (by omega)) (h3 (by omega)).symm⟩

/-- The whole function around the `ends` of a kernel. -/
noncomputable def lfInG (ends g : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat then
    nbrSelS (ends x) (g x)
  else lfInRest g x

set_option maxRecDepth 8000 in
/-- **The whole function encloses strictly**, if the ends do where they pass the test, and the slow path
does. -/
theorem lfInG_spec {ends g : Binary64 → Binary64 × Binary64} {L : ℝ}
    (he : ∀ x : Binary64, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → nbrOKS (ends x).1 (ends x).2 →
      EnclX (ends x).1 (ends x).2 (Real.log (val x) / L))
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      EnclX (g x).1 (g x).2 (Real.log (val x) / L)) ∧ Log2SpecEnds64In g) :
    (∀ x : Binary64, Fin64 x → 0 < val x → EnclX (lfInG ends g x).1 (lfInG ends g x).2
      (Real.log (val x) / L)) ∧ Log2SpecEnds64In (lfInG ends g) := by
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := l64Shell_ends (fun x => x)
  have h0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hs : ∀ x : Binary64, ¬ (Fin64 x ∧ 0 < val x) →
      lfInG ends g x = (l64Shell (fun x => x) x, l64Shell (fun x => x) x) := by
    intro x hx
    unfold lfInG lfInRest
    rw [ite_eq_right_iff.2 (fun h => absurd ⟨(lq64_cond h).1, h0.trans_le (lq64_cond h).2⟩ hx),
      ite_eq_right_iff.2 (fun h => absurd (l64_pos_of_test h) hx)]
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold lfInG
    split_ifs with hc
    · exact nbrSelS_enclX (he x hx (lq64_cond hc).2) (hg.1 x hx hpos)
    · unfold lfInRest
      rw [ite_eq_left ((l64Test _ (toNatBits_lt64 x)).2 (word_pos64 hx hpos))]
      exact hg.1 x hx hpos
  · rw [hs x (fun hc => by linarith only [hc.2, h]), hz x hx h]
  · rw [hs x (fun hc => by linarith only [hc.2, h])]; exact ⟨hneg x hx h, hneg x hx h⟩
  · rw [hs x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact ⟨hnan x hx, hnan x hx⟩
  · rw [hs _ (fun hc => absurd hc.1 (by decide)), hinf]
  · rw [hs _ (fun hc => absurd hc.1 (by decide))]; exact ⟨hninf, hninf⟩

/-- **The interval version with the fast path encloses strictly**, given a slow path that does. -/
theorem lfInQFn_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L) (h1 : lfInOneOK e P = true) {g : Fn1DI}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      EnclX (g.run x).1 (g.run x).2 (Real.log (val x) / L)) ∧ Log2SpecEnds64In g.run)
    (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → EnclX ((lfInQFn e P g cold name).run x).1
      ((lfInQFn e P g cold name).run x).2 (Real.log (val x) / L)) ∧
      Log2SpecEnds64In (lfInQFn e P g cold name).run := by
  have hr : (lfInQFn e P g cold name).run = lfInG (lfInEnds e P) g.run := by
    funext x
    rw [lfInQFn_run]
    unfold lfInF lfInQF lfInG
    split_ifs <;> rfl
  rw [hr]
  exact lfInG_spec (fun x hx hn => lfInEnds_spec hP he hW h1 hx hn) hg

/-- `lfInQFn_spec` in base `e`. -/
theorem lfInQFn_log {P : LFWords} (hP : LFAll P 1) (hW : LFWidth P 1) (h1 : lfInOneOK true P = true)
    {g : Fn1DI} (hg : LogSpec64In g.run) (cold name : String) :
    LogSpec64In (lfInQFn true P g cold name).run := by
  unfold LogSpec64In at hg ⊢
  have h := lfInQFn_spec hP (fun _ => rfl) hW h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

/-! ## Without FMA -/

/-- `w` without FMA. -/
def lfInWN (N : LFWordsN) (v2 h : Binary64) : Binary64 := nbrHalf wNbrLf h - v2 * d64 N.cE

/-- The ends without FMA. -/
def lfInEndsN (e : Bool) (P : LFWords) (N : LFWordsN) (x : Binary64) : Binary64 × Binary64 :=
  ((lfCoreN e P N x).1 + ((lfCoreN e P N x).2 - lfInWN N (lfV2N P x) (lfCoreN e P N x).1),
    (lfCoreN e P N x).1 + ((lfCoreN e P N x).2 + lfInWN N (lfV2N P x) (lfCoreN e P N x).1))

/-- The program without FMA, `g` its slow path, printed as the cold function `cold`. -/
def lfInQFnN (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, .note (.rem "Fast path on positive normal x") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreNIR e P N
      -- w: [l, v2, h, …]
      (.note (.rem "\nlo, hi = h + (l -+ w), w about half an ulp of h less the error of h + l") <|
       .let_ "w" (.sub64 (nbrHalfIR wNbrLf (v# 2)) (.mul64 (v# 1) (.f64 N.cE)))
      -- lo: [w, l, v2, h, …]
      (.let_ "lo" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
      -- hi: [lo, w, l, v2, h, …]
      (.let_ "hi" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
        (nbrEndSIR (g.cold cold (v# 19))))))) (lfInRestIR g cold)⟩

theorem lfInQFnN_run (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1DI) (cold name : String)
    (x : Binary64) : (lfInQFnN e P N g cold name).run x = lfInG (lfInEndsN e P N) g.run x := by
  have h0 : (lfInQFnN e P N g cold name).run x =
      (((lfInQFnN e P N g cold name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((lfInQFnN e P N g cold name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil)).2.1) := rfl
  rw [h0]
  unfold lfInQFnN lfInG
  simp only [Exp.evalP, lfCoreNIR_eval, nbrHalfIR, nbrEndSIR, Fn1DI.cold_eval, Env.get, decide_eq_true_eq]
  by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat
  · simp only [hc, ↓reduceIte]
    unfold nbrSelS lfInEndsN lfInWN nbrOKS nbrHalf
    dsimp only
    split_ifs <;> rfl
  · simp only [hc, ↓reduceIte]
    rw [lfInRestIR_eval]

/-- At `x = 1` the test fails. -/
def lfInOneOKN (e : Bool) (P : LFWords) (N : LFWordsN) : Bool :=
  !decide (nbrOKS (lfInEndsN e P N (d64 wOne64)).1 (lfInEndsN e P N (d64 wOne64)).2)

/-- **The interval version without FMA encloses strictly**, given a slow path that does. -/
theorem lfInQFnN_spec {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) (h1 : lfInOneOKN e P N = true) {g : Fn1DI}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      EnclX (g.run x).1 (g.run x).2 (Real.log (val x) / L)) ∧ Log2SpecEnds64In g.run)
    (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → EnclX ((lfInQFnN e P N g cold name).run x).1
      ((lfInQFnN e P N g cold name).run x).2 (Real.log (val x) / L)) ∧
      Log2SpecEnds64In (lfInQFnN e P N g cold name).run := by
  rw [show (lfInQFnN e P N g cold name).run = lfInG (lfInEndsN e P N) g.run from
    funext (lfInQFnN_run e P N g cold name)]
  refine lfInG_spec (fun x hx hn ht => ?_) hg
  by_cases hx1 : val x = 1
  · rw [lf_eq_one hx hx1] at ht
    simp only [lfInOneOKN, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact absurd ht h1
  obtain ⟨c, δ, M, h⟩ := lfCoreN_near hP he hx hn hx1
  refine lfNear_ends h (fun U fu vu hU0 hU1 hqU => ?_) ht
  have hq0 := h.hw.1
  obtain ⟨fm, vm⟩ := mul_ok h.fv2 h.fE (by
    rw [h.vE, abs_of_nonneg hq0]; linarith only [hqU, hU1, show (1 : ℝ) ≤ 2 ^ 64 by norm_num])
  rw [h.vE] at vm
  have rm := rn_err (val (lfV2N P x) * (c / 2 ^ 53))
  rw [← vm, abs_of_nonneg hq0] at rm
  obtain ⟨m1, m2⟩ := abs_le.1 rm
  obtain ⟨fw, vw⟩ := sub_ok fu fm (by
    rw [vu, abs_le]
    constructor <;> linarith only [m1, m2, hq0, hqU, hU0, hU1, show (8 : ℝ) ≤ 2 ^ 64 by norm_num])
  refine ⟨fw, ?_⟩
  have rw' := rn_err (U - val (lfV2N P x * d64 N.cE))
  rw [← vu, ← vw, vu] at rw'
  change |val (lfInWN N (lfV2N P x) (lfCoreN e P N x).1) - _| ≤ _ at rw'
  set w := lfInWN N (lfV2N P x) (lfCoreN e P N x).1
  have h2 : |U - val (lfV2N P x * d64 N.cE)| ≤ (U - val (lfV2N P x) * (c / 2 ^ 53)) +
      (val (lfV2N P x) * (c / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 200) :=
    abs_le.2 ⟨by linarith only [m1, m2, hqU, hq0, hU0], by linarith only [m1, m2, hqU, hq0, hU0]⟩
  rw [abs_of_nonneg (by linarith only [hqU, hU0] : 0 ≤ -(val (lfV2N P x) * (c / 2 ^ 53)) + U)]
  obtain ⟨r1, r2⟩ := abs_le.1 (rw'.trans (add_le_add_left (div_le_div_of_nonneg_right h2 (by norm_num)) _))
  exact abs_le.2 ⟨by linarith only [r1, r2, m1, m2, hqU, hq0], by linarith only [r1, r2, m1, m2, hqU, hq0]⟩

/-- `lfInQFnN_spec` in base `e`. -/
theorem lfInQFnN_log {P : LFWords} {N : LFWordsN} (hP : LFAllN P N 1) (h1 : lfInOneOKN true P N = true)
    {g : Fn1DI} (hg : LogSpec64In g.run) (cold name : String) :
    LogSpec64In (lfInQFnN true P N g cold name).run := by
  unfold LogSpec64In at hg ⊢
  have h := lfInQFnN_spec hP (fun _ => rfl) h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log
