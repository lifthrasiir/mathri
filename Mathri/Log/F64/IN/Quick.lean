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

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 2^-13`. -/
def wNbrL : BitVec 64 := 0x0350010000000000#64

/-! ## The Lean model -/

/-- `w`, from the `h` and the `v²` of the kernel. -/
noncomputable def lfInW (P : LFWords) (v2 h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-v2) (d64 P.cE) (nbrHalf wNbrL h)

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
  .let_ (.bits64 (v# 0))
    (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (g.cold cold (v# 1))
      (.let_ (.ofBits64 (.ite (.ult (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 1#64))
          (.word 0xfff0000000000000#64)
          (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.word 0x7ff0000000000000#64)
            (.word 0x7ff8000000000000#64))))
        (.tcons (v# 0) (.tcons (v# 0) .tnil))))

/-- The ends from `[l, v2, h, …]`, with `slow` in the context `[hi, lo, w, l, v2, h, …]`. -/
def lfInEndIR (P : LFWords) {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ)
    (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- w: [l, v2, h, …]
  .let_ (.fma64 (.neg64 (v# 1)) (.f64 P.cE) (nbrHalfIR wNbrL (v# 2)))
  -- lo: [w, l, v2, h, …]
  (.let_ (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
  -- hi: [lo, w, l, v2, h, …]
  (.let_ (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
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
  ⟨name, .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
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
    (hU2 : H < U * 2 ^ 54) (hq0 : 0 ≤ q) (hq : q ≤ M / 10 / 2 ^ 53)
    (hw : Rnd w (-q + U * (1 - 1 / 2 ^ 13)))
    (hδ : δ + (l + (q + H / 2 ^ 70)) / 2 ^ 53 + 1 / 2 ^ 200 ≤ q + H / 2 ^ 70)
    (hδ' : δ' = 1 - w / U) :
    0 < U ∧ w = U * (1 - δ') ∧ δ' ≤ 1 / 4 ∧ 0 ≤ w ∧ w ≤ U ∧
      δ + ((l + w) / 2 ^ 53 + 1 / 2 ^ 200) < δ' * U := by
  have hU0 : 0 < U := by linarith only [hM0, hM, hU2]
  have hqU : q ≤ 21 / 100 * U := by linarith only [hq, hM, hU2, hU0]
  have hU3 : 1 / 2 ^ 116 ≤ U := by linarith only [hM0, hM, hU2]
  rw [Rnd, abs_of_nonneg (a := -q + U * (1 - 1 / 2 ^ 13)) (by linarith only [hqU, hU0])] at hw
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have e1 : δ' * U = U - w := by rw [hδ']; field_simp
  have e2 : w = U * (1 - δ') := by linarith only [e1]
  refine ⟨hU0, e2, ?_, by linarith only [w1, hqU, hU3], by linarith only [w2, hq0, hU3], ?_⟩
  · have : δ' * U ≤ 1 / 4 * U := by rw [e1]; linarith only [w1, hqU, hU3]
    exact le_of_mul_le_mul_right this hU0
  · rw [e1]
    linarith only [hδ, w2, hU2, hU3, hq0, hqU]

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
  set Y := Real.log (val x) / L
  unfold lfInEnds at ht ⊢
  dsimp only at ht ⊢
  have hM0 := h.hM0
  obtain ⟨hh1, hh2⟩ := h.hh
  have hM1 := h.hM1
  have fh := h.fh
  have fl := h.fl
  have fv2 := h.fv2
  have hl := h.hl
  have hq := h.hw
  have hδ := h.hδ
  have hY := h.hY
  have vE := h.vE
  set hd := (lfCore e P x).1
  set l := (lfCore e P x).2
  set v2 := lfV P x * lfV P x
  set q := val v2 * (c / 2 ^ 53) with hqd
  have p900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fu, i, vu, i1, i2⟩ := nbrHalf_spec (K := wNbrL) (D := 2 ^ 40) (by decide) (by norm_num)
    (by norm_num) fh (p900.trans (by linarith only [hh2, hM0]))
  have vu' : val (nbrHalf wNbrL hd) = 2 ^ i * (1 - 1 / 2 ^ 13) := by rw [vu]; norm_num
  have hi := two_zpow_pos i
  have hU : (2 : ℝ) ^ i ≤ 1 := by linarith only [i1, hh1, hM1]
  -- `w`
  have e0 : val (-v2) * val (d64 P.cE) + val (nbrHalf wNbrL hd) = -q + 2 ^ i * (1 - 1 / 2 ^ 13) := by
    rw [val_neg fv2, vE, vu', hqd]; ring
  have hqb : |-q + (2 : ℝ) ^ i * (1 - 1 / 2 ^ 13)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [hq.1, hq.2, hM1, hi, hU]
  have fw : Fin64 (lfInW P v2 hd) := fma_fin (neg_fin fv2) h.fE fu
    (big64 (by rw [e0]; exact hqb.trans (by norm_num)))
  have rw' : Rnd (val (lfInW P v2 hd)) (-q + 2 ^ i * (1 - 1 / 2 ^ 13)) := by
    rw [Rnd, ← e0]; unfold lfInW; rw [fma_val fw]; exact rn_err _
  set w := lfInW P v2 hd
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

/-- The test of a positive finite input. -/
private theorem l64_pos_of_test {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat < (0x7fefffffffffffff#64).toNat) :
    Fin64 x ∧ 0 < val x := by
  have hb := (l64Test _ (toNatBits_lt64 x)).1 h
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨h1, -, h3, -⟩ := val_word_sign x hx
  exact ⟨hx, lt_of_le_of_ne (h1 (by omega)) (h3 (by omega)).symm⟩

set_option maxRecDepth 8000 in
/-- **The interval version with the fast path encloses strictly**, given a slow path that does. -/
theorem lfInQFn_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L) (h1 : lfInOneOK e P = true) {g : Fn1DI}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x →
      EnclX (g.run x).1 (g.run x).2 (Real.log (val x) / L)) ∧ Log2SpecEnds64In g.run)
    (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → EnclX ((lfInQFn e P g cold name).run x).1
      ((lfInQFn e P g cold name).run x).2 (Real.log (val x) / L)) ∧
      Log2SpecEnds64In (lfInQFn e P g cold name).run := by
  rw [show (lfInQFn e P g cold name).run = lfInF e P g.run from
    funext (lfInQFn_run e P g cold name)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := l64Shell_ends (fun x => x)
  have h0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  have hs : ∀ x : Binary64, ¬ (Fin64 x ∧ 0 < val x) →
      lfInF e P g.run x = (l64Shell (fun x => x) x, l64Shell (fun x => x) x) := by
    intro x hx
    unfold lfInF lfInRest
    rw [ite_eq_right_iff.2 (fun h => absurd ⟨(lq64_cond h).1, h0.trans_le (lq64_cond h).2⟩ hx),
      ite_eq_right_iff.2 (fun h => absurd (l64_pos_of_test h) hx)]
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold lfInF lfInQF
    split_ifs with hc
    · exact nbrSelS_enclX (lfInEnds_spec hP he hW h1 hx (lq64_cond hc).2) (hg.1 x hx hpos)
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

/-- `lfInQFn_spec` in base `e`. -/
theorem lfInQFn_log {P : LFWords} (hP : LFAll P 1) (hW : LFWidth P 1) (h1 : lfInOneOK true P = true)
    {g : Fn1DI} (hg : LogSpec64In g.run) (cold name : String) :
    LogSpec64In (lfInQFn true P g cold name).run := by
  unfold LogSpec64In at hg ⊢
  have h := lfInQFn_spec hP (fun _ => rfl) hW h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log
