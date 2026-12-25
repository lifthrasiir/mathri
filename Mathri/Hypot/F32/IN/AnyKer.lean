/-
The kernel of `hypotf_in` (`Mathri.Hypot.F32.IN.Kernel`) when every operation rounds in a mode `m`
(`ikFM`, `ikIR_evalM`), and what each step gives in every mode.

The modes fall in three kinds, by what they do to a nonnegative real: the two nearest modes, those
that round it down (`down`, `towardZero`) and those that round it up (`up`, `away`).
* Every rounding is monotone and exact on the grid. So for a binary32 `z ≥ 0` with `z ≤ h`
  (`h = √(x² + y²)`): `z² ≤ x² + y²` gives `z² ≤ s`, `z ≤ √s`, `z ≤ r`, `z ≤ c`, and the same with
  `≥` (`c_sandwich`): no binary32 lies strictly between `h` and `c`, nor at `h` unless it is `c`.
* Every intermediate is a multiple of `2^-298` (`roundAtM_mult`), so a nonzero one is normal.
* The sign of `E = (sl - d)`, `sl = small - (s - big)`, `d = c² - s`: in the nearest modes `sl` is
  the exact `x² + y² - s` (Fast2Sum, `f2sM`) and `d` exact, so `E` is the rounding of `x² + y² - c²`;
  rounding down, `s ≤ x² + y²` and `c² ≤ s` give `sl ≥ 0 ≥ d`, rounding up the reverse, and each of
  them is zero only when exact.
-/
module

public import Mathri.Hypot.F32.IN.Kernel
public import Mathri.Hypot.F32.CR.Spec
public import Mathri.F64.Mode
public import Mathri.F64.ModeSqrt
public import Mathri.F64.ModeRound
import Mathri.F64.FastSum
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq
open Mathri.IR (Mode)

/-! ## The kinds of modes -/

/-- The nearest modes. -/
def IsNear (m : Mode) : Prop := m = .nearest ∨ m = .nearestAway

/-- The modes that round a nonnegative real down. -/
def IsDn (m : Mode) : Prop := m = .down ∨ m = .towardZero

/-- The modes that round a nonnegative real up. -/
def IsUp (m : Mode) : Prop := m = .up ∨ m = .away

theorem mode_kinds (m : Mode) : IsNear m ∨ IsDn m ∨ IsUp m := by
  cases m
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr (.inl (.inr rfl))
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl (.inl rfl))
  · exact .inr (.inr (.inr rfl))

theorem dn_le (f : FloatFormat) {m : Mode} (hm : IsDn m) {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt f z m ≤ z := by
  rw [Model.roundAt_eq_round]
  rcases hm with rfl | rfl
  · exact round_floor_le z
  · exact ((round_trunc_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf f) z).1 hz).2.1

theorem up_ge (f : FloatFormat) {m : Mode} (hm : IsUp m) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ Model.roundAt f z m := by
  rw [Model.roundAt_eq_round]
  rcases hm with rfl | rfl
  · exact le_round_ceil z
  · exact ((round_away_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf f) z).1 hz).2.1

/-- The rounding error of a sum of two binary64 values is a binary64 value, in a nearest mode. -/
theorem add_err_onGridM {m : Mode} (hm : IsNear m) {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) :
    OnGrid (a + b - Model.roundAt fmt (a + b) m) := by
  rcases hm with rfl | rfl
  · exact add_err_onGrid ha hb
  · have h := FloatLib.Floats.Formats.Flocq.add_round_error_generic (β := FloatLib.Numerics.binaryRadix)
      (fexp := Model.fexpOf fmt) (rnd := nearestChoice nearestAwayChoice)
      ((onGrid_iff _).2 ha) ((onGrid_iff _).2 hb)
    obtain ⟨n, e, hn, hn', he⟩ := (onGrid_iff _).1 h
    refine ⟨-n, e, ?_, by rwa [abs_neg], he⟩
    have : Model.roundAt fmt (a + b) .nearestAway = round (β := FloatLib.Numerics.binaryRadix)
        (fexp := Model.fexpOf fmt) (nearestChoice nearestAwayChoice) (a + b) := rfl
    rw [this]; push_cast; linarith

theorem onGrid_roundAtM (m : Mode) (z : ℝ) : OnGrid (Model.roundAt fmt z m) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z m)

theorem onGrid_roundAtM32 (m : Mode) (z : ℝ) : F32.OnGrid (Model.roundAt F32.fmt z m) :=
  (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt z m)

/-- Rounding in any mode keeps a multiple of `2^q` a multiple of `2^q`. -/
theorem roundAtM_mult (m : Mode) {q : ℤ} (hq : -1074 ≤ q) {z : ℝ} {k : ℤ} (hz : z = k * 2 ^ q) :
    ∃ k' : ℤ, Model.roundAt fmt z m = k' * 2 ^ q := by
  by_cases hk : |k| < 2 ^ 53
  · exact ⟨k, by rw [hz, roundAtM_of_onGrid m (onGrid_of_int k q hk hq)]⟩
  have hp := two_zpow_pos q
  have e53 : (2 : ℝ) ^ (q + 53) = 2 ^ 53 * 2 ^ q := by
    rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have hk' : (2 : ℝ) ^ 53 ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hk
  have hzb : (2 : ℝ) ^ (q + 53) ≤ |z| := by
    rw [hz, abs_mul, abs_of_pos hp, e53]; exact mul_le_mul_of_nonneg_right hk' hp.le
  have g : OnGrid ((2 : ℝ) ^ (q + 53)) := by
    simpa using onGrid_of_int 1 (q + 53) (by norm_num) (by omega)
  have hR : (2 : ℝ) ^ (q + 53) ≤ |Model.roundAt fmt z m| := by
    rcases le_or_gt 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hzb
      have := Model.roundAt_mono fmt hzb m
      rw [roundAtM_of_onGrid m g] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_neg h0] at hzb
      have := Model.roundAt_mono fmt (show z ≤ -2 ^ (q + 53) by linarith) m
      rw [roundAtM_of_onGrid m (onGrid_neg g)] at this
      exact (le_neg.1 this).trans (neg_le_abs _)
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAtM m z) (q + 53) hR
  refine ⟨n * 2, ?_⟩
  rw [hn, show q + 53 - 52 = q + 1 by ring, zpow_add₀ (by norm_num)]
  push_cast; ring

/-- Rounding preserves the sign of a multiple of `2^-298`, and a nonzero one stays nonzero. -/
theorem roundAtM_sign (m : Mode) {z : ℝ} {k : ℤ} (hz : z = k * 2 ^ (-298 : ℤ)) :
    (Model.roundAt fmt z m = 0 ↔ z = 0) ∧ (0 < Model.roundAt fmt z m ↔ 0 < z) := by
  have g : OnGrid ((2 : ℝ) ^ (-298 : ℤ)) := by
    simpa using onGrid_of_int 1 (-298) (by norm_num) (by norm_num)
  have hp := two_zpow_pos (-298 : ℤ)
  have r0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hz' : z ≤ -2 ^ (-298 : ℤ) := by
      rw [hz]
      have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith only [this, hp]
    have := Model.roundAt_mono fmt hz' m
    rw [roundAtM_of_onGrid m (onGrid_neg g)] at this
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith
  · subst hk
    simp only [Int.cast_zero, zero_mul] at hz
    subst hz
    rw [r0]; simp
  · have hz' : 2 ^ (-298 : ℤ) ≤ z := by
      rw [hz]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith only [this, hp]
    have := Model.roundAt_mono fmt hz' m
    rw [roundAtM_of_onGrid m g] at this
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> linarith

/-! ## Grids -/

theorem grid32_64 {z : ℝ} (h : F32.OnGrid z) : OnGrid z := by
  obtain ⟨n, e, rfl, hn, he⟩ := h
  exact ⟨n, e, rfl, by omega, by omega⟩

theorem grid32_sq {z : ℝ} (h : F32.OnGrid z) : OnGrid (z ^ 2) := by
  obtain ⟨M, E, hv, hM, hE⟩ := h
  refine ⟨M * M, 2 * E, ?_, ?_, by omega⟩
  · rw [hv]; push_cast
    rw [show (2 : ℤ) * E = E + E by ring, zpow_add₀ (by norm_num)]; ring
  · rw [abs_mul]
    have h0 := abs_nonneg M
    have : |M| * |M| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hM hM h0 h0
    omega

/-- The square of a binary32 value is a multiple of `2^-298`. -/
theorem grid32_sq_mult {z : ℝ} (h : F32.OnGrid z) : ∃ k : ℤ, z ^ 2 = k * 2 ^ (-298 : ℤ) := by
  obtain ⟨M, E, hv, -, hE⟩ := h
  refine ⟨M * M * 2 ^ (2 * E + 298).toNat, ?_⟩
  rw [hv]; push_cast
  rw [mul_pow, ← zpow_natCast (2 : ℝ) (2 * E + 298).toNat, Int.toNat_of_nonneg (by omega),
    mul_assoc, ← zpow_add₀ (by norm_num), show 2 * E + 298 + -298 = E + E by ring,
    zpow_add₀ (by norm_num)]
  ring

theorem mult_add {a b : ℝ} {q : ℤ} : (∃ k : ℤ, a = k * 2 ^ q) → (∃ k : ℤ, b = k * 2 ^ q) →
    ∃ k : ℤ, a + b = k * 2 ^ q := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, by push_cast; ring⟩

theorem mult_sub {a b : ℝ} {q : ℤ} : (∃ k : ℤ, a = k * 2 ^ q) → (∃ k : ℤ, b = k * 2 ^ q) →
    ∃ k : ℤ, a - b = k * 2 ^ q := by
  rintro ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i - j, by push_cast; ring⟩

/-- Binary32 rounding in any mode is within `2^-23·|z| + 2^-149` of `z`. -/
theorem roundAt32M_err (m : Mode) (z : ℝ) :
    |Model.roundAt F32.fmt z m - z| ≤ 2 ^ (-23 : ℤ) * |z| + 2 ^ (-149 : ℤ) := by
  obtain ⟨δ, e, hr, hδ, he, -⟩ := Model.round_standardModel F32.fmt (roundingFunction m) z
  rw [← Model.roundAt_eq_round] at hr
  rw [Model.unitRoundoffAt_eq, F32.fmt_frac] at hδ
  rw [Model.underflowErrorAt_eq, F32.fmt_minSub] at he
  have e1 : (2 : ℝ) * 2 ^ (-(((23 : ℕ) : ℤ) + 1)) = 2 ^ (-23 : ℤ) := by norm_num
  have e2 : (2 : ℝ) * 2 ^ ((-149 : ℤ) - 1) = 2 ^ (-149 : ℤ) := by norm_num
  rw [e1] at hδ; rw [e2] at he
  rw [hr, show z * (1 + δ) + e - z = z * δ + e by ring]
  calc |z * δ + e| ≤ |z| * |δ| + |e| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |z| * 2 ^ (-23 : ℤ) + 2 ^ (-149 : ℤ) := by gcongr
    _ = 2 ^ (-23 : ℤ) * |z| + 2 ^ (-149 : ℤ) := by ring

/-! ## The kernel in every mode

As `ikIR`, but the overflow test is on the root `r` instead of the word of `c = rnd(r)`, and picks
the ends by two selects: past the largest finite binary32 `M` (`M < r`) the ends are `[M, +∞]`,
and otherwise `c` is finite in every mode. (A branch on that test cost 12% of SPMD throughput.) -/

/-- The largest finite binary32, as a binary64 word. -/
def wM : Nat := 0x47efffffe0000000

/-- The kernel from `c`. -/
def ikMainA (m : Mode) (P Q s : Binary64) (c : Binary32) : Binary32 × Binary32 × Unit :=
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  let d := ExecFloat.Binary.sub (ExecFloat.Binary.mul (extM m c) (extM m c) m) s m
  let cc := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits P)).toNat <
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Q)).toNat)
  let sl := ExecFloat.Binary.sub (if cc = true then P else Q)
    (ExecFloat.Binary.sub s (if cc = true then Q else P) m) m
  ikEnds c wc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.sub sl d m)))

/-- The kernel in the mode `m`. -/
def ikFA (m : Mode) (X Y : Binary64) : Binary32 × Binary32 × Unit :=
  let P := ExecFloat.Binary.mul X X m
  let Q := ExecFloat.Binary.mul Y Y m
  let s := ExecFloat.Binary.add P Q m
  let q := ExecFloat.Binary.sqrt s m
  let r := ikMainA m P Q s (rndM m q)
  let ov := decide ((ExecFloat.Binary.ofNatBits wM : Binary64) < q)
  (if ov = true then ExecFloat.Binary.ofNatBits (0x7f7fffff#32).toNat else r.1,
    if ov = true then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat else r.2.1, ())

/-- The kernel, of the parameters `[X, Y]`. -/
def ikIRA : Exp [.f64, .f64] (.tup [.f32, .f32]) :=
  -- P: [P, Y, X]
  .note (.rem "Enclosure of h = sqrt(X^2 + Y^2) in any rounding mode: c = sqrt(s) rounded") <|
  .note (.rem "to float, then the side of h from the sign of X^2 + Y^2 - c^2.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  -- Q: [Q, P, Y, X]
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  -- s: [s, Q, P, Y, X]
  (.let_ "s" (.add64 (v# 1) (v# 0))
  -- q: [q, s, Q, P, Y, X]
  (.let_ "q" (.sqrt64 (v# 0))
  -- c: [c, q, s, Q, P, Y, X]
  (.let_ "c" (.rnd (v# 0))
  -- wc: [wc, c, q, s, Q, P, Y, X]
  (.let_ "wc" (.bits (v# 0))
  -- d: [d, wc, c, q, s, Q, P, Y, X]
  (.note (.rem "sl - d has the sign of X^2 + Y^2 - c^2: sl = X^2 + Y^2 - s, d = c^2 - s.") <|
   .let_ "d" (.sub64 (.mul64 (.ext (v# 1)) (.ext (v# 1))) (v# 3))
  -- cc: [cc, d, wc, c, q, s, Q, P, Y, X]
  (.let_ "cc" (.ult (.bits64 (v# 6)) (.bits64 (v# 5)))
  -- sl: [sl, cc, d, wc, c, q, s, Q, P, Y, X]
  (.let_ "sl" (.sub64 (.ite (v# 0) (v# 7) (v# 6)) (.sub64 (v# 5) (.ite (v# 0) (v# 6) (v# 7))))
  -- we: [we, sl, cc, d, wc, c, q, ...]
  (.let_ "we" (.bits64 (.sub64 (v# 0) (v# 2)))
  -- nz: [nz, we, sl, cc, d, wc, c, q, ...]
  (.note (.rem "nz: h != c; dn: h < c. The ends step the bits of c, without a branch.") <|
   .let_ "nz" (.shr (.iadd (.and (v# 0) (.word 0x7fffffffffffffff#64))
      (.word 0x7fffffffffffffff#64)) 63)
  -- dn: [dn, nz, we, sl, cc, d, wc, c, q, ...]
  (.let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 1) 63)) 1)
  -- ov: [ov, dn, nz, we, sl, cc, d, wc, c, q, ...]
  (.note (.rem "ov: h is past the largest float: the ends are [largest float, +inf].") <|
   .let_ "ov" (.lt64 (.f64 wM) (v# 8))
    (.ite (.expect (v# 0) false)
      (.tcons (.ofBits (.word 0x7f7fffff#32)) (.tcons (.ofBits (.word 0x7f800000#32)) .tnil))
      (.tcons (.ofBits (.isub (v# 7) (.trunc (v# 1))))
        (.tcons (.ofBits (.iadd (v# 7) (.trunc (.isub (v# 2) (v# 1))))) .tnil)))))))))))))))

/-- The kernel as a call, on two binary64 expressions. -/
def ikCallA {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f64, .f64]) (params := ["X", "Y"]) "hypotf_in_ker" .hot ikIRA
    (.tcons X (.tcons Y .tnil))

private theorem ends_bits (we a : BitVec 64) (ha : a.toNat = we.toNat % 2 ^ 63) :
    let nz := (a + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (we >>> 63)) >>> 1
    (a = 0 → dn.setWidth 32 = 0 ∧ (nz - dn).setWidth 32 = 0) ∧
    (a ≠ 0 → we < 0x8000000000000000#64 →
      dn.setWidth 32 = 0 ∧ (nz - dn).setWidth 32 = 1) ∧
    (a ≠ 0 → ¬ we < 0x8000000000000000#64 →
      dn.setWidth 32 = 1 ∧ (nz - dn).setWidth 32 = 0) := by
  intro nz dn
  refine ⟨fun h => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩⟩ <;>
    simp only [nz, dn] at * <;> bv_omega

private theorem and_mask (we : BitVec 64) :
    (we &&& 0x7fffffffffffffff#64).toNat = we.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem ikEnds_arith (c : Binary32) (we : BitVec 64) :
    ikEnds c (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) we =
      let nz := ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
      let dn := (nz + (we >>> 63)) >>> 1
      (ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - dn.setWidth 32).toNat,
        ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (nz - dn).setWidth 32).toNat, ()) := by
  obtain ⟨h0, hp, hn⟩ := ends_bits we _ (and_mask we)
  have hc : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat : Binary32) = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F32.bits32_lt c),
      ExecFloat.Binary.ofNatBits_toNatBits]
  unfold ikEnds
  dsimp only
  split_ifs with h1 h2
  · have h1' : we &&& 0x7fffffffffffffff#64 = 0 := by
      bv_omega
    obtain ⟨a, b⟩ := h0 h1'
    rw [a, b, sub_zero, add_zero, hc]
  · have h1' : we &&& 0x7fffffffffffffff#64 ≠ 0 := by
      intro h; apply h1; rw [h]; decide
    obtain ⟨a, b⟩ := hp h1' (BitVec.lt_def.2 h2)
    rw [a, b, sub_zero, hc]; rfl
  · have h1' : we &&& 0x7fffffffffffffff#64 ≠ 0 := by
      intro h; apply h1; rw [h]; decide
    obtain ⟨a, b⟩ := hn h1' (fun h => h2 (BitVec.lt_def.1 h))
    rw [a, b, add_zero, hc]; rfl

set_option maxRecDepth 8000 in
private theorem ikIRA_evalM (m : Mode) (X Y : Binary64) :
    ikIRA.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X .nil)) =
      ikFA m X Y := by
  simp only [ikIRA, ikFA, ikMainA, ikEnds_arith, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem ikCallA_evalM (m : Mode) {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (ikCallA X Y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ikFA m (X.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (Y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [ikCallA, Exp.evalM, Env.pushT]
  exact ikIRA_evalM m _ _

/-- The interval program around a kernel computes, in the mode `m`, the function around its
model in that mode. -/
theorem hShellIRI_runM (m : Mode) {ker : Exp KCtx (.tup [.f32, .f32])}
    {kerF : Binary32 → Binary32 → Binary32 × Binary32 × Unit}
    (hk : ∀ x y : Binary32, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = kerF x y)
    (x y : Binary32) :
    (hShellIRI ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hShellI kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) := funext₂ fun x y => (hk x y).symm
  rfl

end Mathri.Hypot.F32
