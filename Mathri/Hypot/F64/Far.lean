/-
`hypot` where one argument is below `2^-26` of the other: the norm lies above the larger `X = |x|` by less
than half its unit, so it rounds to `X` and `[X, X⁺]` encloses it. The fast paths compute squares, which
overflow or underflow on such pairs away from 1, and their neighbour tests fail; the slow paths take a
hundred cycles and, in a vector, one call per lane. This test and its answer are a few steps on the
words `h ≥ l` of `|x|` and `|y|`:

    ((l + 27·2^52) - h) & (h - 0x7ff0000000000000) has its top bit set:  h is finite, and l below it by more
                                                                        than 27 exponents
* `farFn`, `farFn_spec`: `X`, else another program within `2^p` ulp, called cold;
* `farInFn`, `farInFn_spec`: `[X, X⁺]`, or `[X, X]` for `l = 0`, else another interval program, called cold.

Both keep the promise of the program they guard. They are called from the rare arm of a fast path as plain
functions (`Inline.dontCare`), whose vector version answers the far lanes at once.
-/
module

public import Mathri.Hypot.F64.Fn
public import Mathri.Promise.DualIn
public import Mathri.F64.Interval
import Mathri.Hypot.F64.CR.Clamp
import Mathri.Hypot.Promise
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## The program -/

/-- The larger word. -/
def hiW (a b : BitVec 64) : BitVec 64 := if a.toNat < b.toNat then b else a

/-- The smaller word. -/
def loW (a b : BitVec 64) : BitVec 64 := if a.toNat < b.toNat then a else b

/-- The test. -/
def isFar (l h : BitVec 64) : Prop :=
  (0x7fffffffffffffff#64).toNat <
    (((l + 0x01b0000000000000#64) - h) &&& (h - 0x7ff0000000000000#64)).toNat

instance (l h : BitVec 64) : Decidable (isFar l h) := by unfold isFar; infer_instance

/-- `X⁺`, or `X` for `l = 0`. -/
def upW (l h : BitVec 64) : BitVec 64 := h + ((l + 0x7fffffffffffffff#64) >>> 63)

/-- The context past the sorting: `[l, h, c, wy, wx, y, x]`. -/
abbrev SCtx : List Ty := [.u64, .u64, .bool, .u64, .u64, .f64, .f64]

/-- `yes` on the far pairs, else `no`. -/
def farIR {τ : Ty} (yes no : Exp SCtx τ) : Exp [.f64, .f64] τ :=
  .let_ "wx" (.note (.rem "h >= l: the words of |x| and |y|.") (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "c" (.ult (v# 1) (v# 0))
  (.let_ "h" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "l" (.ite (v# 1) (v# 3) (v# 2))
  (.ite (.note (.rem "h finite and above 2^27*l: h decides the result.") <|
      .ult (.word 0x7fffffffffffffff#64)
      (.and (.isub (.iadd (v# 0) (.word 0x01b0000000000000#64)) (v# 1))
        (.isub (v# 1) (.word 0x7ff0000000000000#64))))
    yes no)))))

/-- The environment past the sorting. -/
def sEnv (x y : Binary64) : Env SCtx :=
  .cons (loW (wAbs x) (wAbs y)) (.cons (hiW (wAbs x) (wAbs y))
    (.cons (decide ((wAbs x).toNat < (wAbs y).toNat)) (.cons (wAbs y) (.cons (wAbs x)
      (.cons y (.cons x .nil))))))

theorem farIR_eval {τ : Ty} (yes no : Exp SCtx τ) (x y : Binary64) :
    (farIR yes no).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
        yes.evalP (fun w => ExecFloat.Binary.ofNatBits w) (sEnv x y)
      else no.evalP (fun w => ExecFloat.Binary.ofNatBits w) (sEnv x y) := by
  unfold farIR sEnv
  by_cases h : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))
  · rw [ite_eq_left h]
    unfold isFar hiW loW wAbs at h
    unfold hiW loW wAbs
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    exact ite_eq_left h
  · rw [ite_eq_right h]
    unfold isFar hiW loW wAbs at h
    unfold hiW loW wAbs
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    exact ite_eq_right h

/-- The cold call in the context of `farIR`, with the names of the arguments that the programs of `hypot`
give the same functions. -/
def farSlowIR {τ : Ty} (body : Exp [.f64, .f64] τ) (slowName : String) : Exp SCtx τ :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold body
    (.tcons (v# 6) (.tcons (v# 5) .tnil))

/-- `X`, else `slow`. -/
def farFn (slow : Fn2D) (slowName name : String) : Fn2D :=
  ⟨name, farIR (.ofBits64 (v# 1)) (farSlowIR slow.body slowName)⟩

/-- `[X, X⁺]`, else `slow`. -/
def farInFn (slow : Fn2DI) (slowName name : String) : Fn2DI :=
  ⟨name, farIR (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (.iadd (v# 1)
      (.shr (.iadd (v# 0) (.word 0x7fffffffffffffff#64)) 63))) .tnil))
    (farSlowIR slow.body slowName)⟩

theorem farFn_run (slow : Fn2D) (slowName name : String) (x y : Binary64) :
    (farFn slow slowName name).run x y =
      if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
        ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat else slow.run x y := by
  rw [Fn2D.run, show (farFn slow slowName name).body = farIR _ _ from rfl, Exp.eval, farIR_eval]
  split_ifs <;> rfl

theorem farInFn_run (slow : Fn2DI) (slowName name : String) (x y : Binary64) :
    (farInFn slow slowName name).run x y =
      if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
        (ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat,
          ExecFloat.Binary.ofNatBits (upW (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).toNat)
      else slow.run x y := by
  rw [Fn2DI.run, show (farInFn slow slowName name).body = farIR _ _ from rfl, Exp.eval, farIR_eval]
  split_ifs <;> rfl

/-- The call from the rare arm of a fast path, a plain function. -/
def _root_.Mathri.IR.Fn2DI.plain {Γ : List Ty} (g : Fn2DI) (name : String) (x y : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) name .dontCare g.body (.tcons x (.tcons y .tnil))

def _root_.Mathri.IR.Fn2D.plain {Γ : List Ty} (g : Fn2D) (name : String) (x y : Exp Γ .f64) :
    Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) name .dontCare g.body (.tcons x (.tcons y .tnil))

/-! ## Words -/

private theorem lo_le_hi (a b : BitVec 64) : (loW a b).toNat ≤ (hiW a b).toNat := by
  unfold loW hiW; split_ifs <;> omega

private theorem wAbs_toNat (x : Binary64) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have := toNatBits_lt64 x
  unfold wAbs
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem abs_val_wAbs {x : Binary64} (hx : Fin64 x) : |val x| = wordVal (wAbs x).toNat := by
  rw [← val_abs hx, val_eq_wordVal (abs_fin hx) (by rw [toNatBits_abs64]; omega), toNatBits_abs64, wAbs_toNat]

private theorem isFar_iff {l h : BitVec 64} (hlh : l.toNat ≤ h.toNat) (hh : h.toNat < 2 ^ 63)
    (hf : isFar l h) : l.toNat + 27 * 2 ^ 52 < h.toNat ∧ h.toNat < 2047 * 2 ^ 52 := by
  unfold isFar at hf
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl] at hf
  have a := hf.trans_le Nat.and_le_left
  have b := hf.trans_le Nat.and_le_right
  rw [BitVec.toNat_sub, BitVec.toNat_add, show (0x01b0000000000000#64).toNat = 27 * 2 ^ 52 from rfl] at a
  rw [BitVec.toNat_sub, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl] at b
  omega

/-- Two positive binary64 values differ by at least `2^-53` times the smaller. -/
private theorem grid_gap {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (h0 : 0 < a) (hab : a < b) :
    1 / 2 ^ 53 * a ≤ b - a := by
  set E := Int.log 2 a with hE
  have h1 : (2 : ℝ) ^ E ≤ a := Int.zpow_log_le_self (by norm_num) h0
  have h2 : a < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) a
  obtain ⟨na, hna⟩ := exists_int_of_le ha E (by rwa [abs_of_pos h0])
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb E (by rw [abs_of_pos (h0.trans hab)]; exact h1.trans hab.le)
  have hp := two_zpow_pos (E - 52)
  have hn : na < nb := by
    rw [hna, hnb] at hab
    exact_mod_cast lt_of_mul_lt_mul_right hab hp.le
  have hn1 : (1 : ℝ) ≤ (nb : ℝ) - na := by
    have : 1 ≤ nb - na := by omega
    exact_mod_cast this
  have e : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  rw [e] at h2
  have k := mul_le_mul_of_nonneg_right hn1 hp.le
  have : b - a = ((nb : ℝ) - na) * 2 ^ (E - 52) := by rw [hna, hnb]; ring
  rw [this]
  linarith only [k, h2]

/-- **The far pairs**: both finite, `X` positive, and the norm `N` from `X` up, by less than half the
unit of `X`; `N = X` exactly for `l = 0`. -/
private theorem far_spec {x y : Binary64} (hf : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))) :
    Fin64 x ∧ Fin64 y ∧ ∃ X : Binary64, X = ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat ∧
      ExecFloat.Binary.toNatBits X = (hiW (wAbs x) (wAbs y)).toNat ∧ Fin64 X ∧ 0 < val X ∧
      val X ≤ norm (val x) (val y) ∧ norm (val x) (val y) < val X + 1 / 2 ^ 53 * val X ∧
      Model.roundAt fmt (norm (val x) (val y)) = val X ∧
      ((loW (wAbs x) (wAbs y)).toNat = 0 → norm (val x) (val y) = val X) ∧
      ((loW (wAbs x) (wAbs y)).toNat ≠ 0 → val X < norm (val x) (val y)) := by
  have a := wAbs_toNat x
  have b := wAbs_toNat y
  have hl : (loW (wAbs x) (wAbs y)).toNat ≤ (hiW (wAbs x) (wAbs y)).toNat := by
    unfold loW hiW; split_ifs <;> omega
  have hh : (hiW (wAbs x) (wAbs y)).toNat < 2 ^ 63 := by unfold hiW; split_ifs <;> omega
  obtain ⟨h1, h2⟩ := isFar_iff hl hh hf
  have hf : Fin64 x ∧ Fin64 y := by
    rw [fin_iff_wAbs, fin_iff_wAbs]
    have : (wAbs x).toNat ≤ (hiW (wAbs x) (wAbs y)).toNat ∧
        (wAbs y).toNat ≤ (hiW (wAbs x) (wAbs y)).toNat := by unfold hiW; split_ifs <;> omega
    omega
  have hN : norm (val x) (val y) = Real.sqrt (wordVal (hiW (wAbs x) (wAbs y)).toNat ^ 2 +
      wordVal (loW (wAbs x) (wAbs y)).toNat ^ 2) := by
    unfold norm hiW loW
    rw [← sq_abs (val x), ← sq_abs (val y), abs_val_wAbs hf.1, abs_val_wAbs hf.2]
    split_ifs
    · rw [add_comm]
    · rfl
  refine ⟨hf.1, hf.2, _, rfl, ?_⟩
  rw [hN]
  generalize hiW (wAbs x) (wAbs y) = h at *
  generalize loW (wAbs x) (wAbs y) = l at *
  have e := bits_lt64 h.toNat h.isLt
  have fX := fin_of_word (n := h.toNat) (by omega)
  have vX := val_eq_wordVal fX (by rw [e]; exact hh)
  rw [e] at vX
  have w0 : wordVal 0 = 0 := by unfold wordVal; norm_num
  have hX : wordVal h.toNat = wordAbs h.toNat := by unfold wordVal; rw [ite_eq_right (by omega)]
  have bX := wordAbs_bounds h.toNat
  rw [← hX] at bX
  have hY0 : 0 ≤ wordVal l.toNat := w0 ▸ wordVal_le (Nat.zero_le _)
  -- `Y < 2^(E - 26)`
  have hY : wordVal l.toNat < 2 ^ (((h.toNat / 2 ^ 52 : ℕ) : ℤ) - 1023 - 26) := by
    have k := wordVal_lt (show l.toNat < (h.toNat / 2 ^ 52 - 26) * 2 ^ 52 by omega)
    refine k.trans_le (le_of_eq ?_)
    unfold wordVal
    rw [ite_eq_right (by omega)]
    unfold wordAbs
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), add_zero, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; omega
  have gX : OnGrid (wordVal h.toNat) := vX ▸ onGrid_val fX
  obtain ⟨c1, c2⟩ := clamp_rn gX bX.1 hY0 hY
  have hX0 : 0 < wordVal h.toNat := (two_zpow_pos _).trans_le bX.1
  rw [vX]
  refine ⟨e, fX, hX0, Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (wordVal l.toNat)]), ?_, c2,
    fun h0 => ?_, fun h0 => ?_⟩
  · refine c1.trans_le ?_
    rw [sub_eq_add_neg _ (53 : ℤ), zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    linarith only [bX.1]
  · rw [h0, w0]; norm_num; exact Real.sqrt_sq hX0.le
  · have : 0 < wordVal l.toNat := w0 ▸ wordVal_lt (Nat.pos_of_ne_zero h0)
    exact Real.lt_sqrt_of_sq_lt (by linarith only [pow_pos this 2])

/-! ## The promises -/

/-- What sends a pair to `slow`. -/
private theorem far_off {x y : Binary64} (hf : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))) :
    ¬ (IsInf64 x ∨ IsInf64 y) ∧ ¬ (ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true) ∧
      ¬ (val x = 0 ∧ val y = 0) := by
  obtain ⟨fx, fy, X, -, -, -, X0, X1, -⟩ := far_spec hf
  have ninf : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
    rintro x (h | h) <;> subst h <;> decide
  refine ⟨fun h => h.elim (fun h => ninf h fx) fun h => ninf h fy,
    fun h => h.elim (fun h => sp64_nan_not_fin h fx) fun h => sp64_nan_not_fin h fy, fun ⟨h, h'⟩ => ?_⟩
  rw [h, h'] at X1
  simp [norm] at X1
  exact absurd X0 (not_lt.2 X1)

/-- **Within `2^p` ulp**, given a slow program that is. -/
theorem farFn_spec {slow : Fn2D} {p : ℤ} (hp : 0 ≤ p) (hS : HypotSpec64 slow.run p) (slowName name : String) :
    HypotSpec64 (farFn slow slowName name).run p := by
  rw [show (farFn slow slowName name).run = _ from funext₂ (farFn_run slow slowName name)]
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨fun x y fx fy => ?_, fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩
  · dsimp only
    split_ifs with hf
    · obtain ⟨-, -, X, hX, -, fX, -, -, -, hr, -⟩ := far_spec hf
      rw [← hX]
      exact .inl (F64.close_of_rn ⟨fX, hr.symm⟩ hp)
    · exact h1 x y fx fy
  · dsimp only; rw [ite_eq_right fun hf => (far_off hf).1 h]; exact h2 x y h
  · dsimp only; rw [ite_eq_right fun hf => (far_off hf).2.1 h]; exact h3 x y h h'
  · dsimp only; rw [ite_eq_right fun hf => (far_off hf).2.2 ⟨hx, hy⟩]; exact h4 x y fx fy hx hy

private theorem up_zero {l h : BitVec 64} (hl : l.toNat = 0) : upW l h = h := by
  obtain rfl : l = 0#64 := BitVec.eq_of_toNat_eq hl
  unfold upW
  rw [show (0#64 + 0x7fffffffffffffff#64) >>> 63 = 0#64 by decide, BitVec.add_zero]

private theorem up_pos {l h : BitVec 64} (hl : l.toNat ≠ 0) (hl2 : l.toNat < 2 ^ 63)
    (hh : h.toNat < 2 ^ 63) : (upW l h).toNat = h.toNat + 1 := by
  unfold upW
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  omega

/-- The next binary64 above `X` ends an enclosure of what lies less than half a unit above it. -/
private theorem encl_next {X : Binary64} {N : ℝ} (fX : Fin64 X) (X0 : 0 < val X) (hN : val X < N)
    (X2 : N < val X + 1 / 2 ^ 53 * val X) :
    EnclX X (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits X + 1)) N := by
  obtain ⟨n1, n2⟩ := next_spec fX X0
  generalize (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits X + 1) : Binary64) = U at n1 n2 ⊢
  -- every binary64 above `X` is above `N`
  have up : ∀ z : Binary64, Fin64 z → val X < val z → N < val z := fun z fz hz => by
    have := grid_gap (onGrid_val fX) (onGrid_val fz) X0 hz
    linarith only [this, X2]
  refine ⟨⟨.inr ⟨fX, hN.le⟩, ?_, fun z fz k1 k2 => ?_⟩, fun _ z fz k => ?_, fun _ _ k => absurd k X0.ne',
    fun k => absurd (X0.trans hN) (not_lt.2 k.le)⟩
  · rcases n1 with n1 | ⟨f, n1⟩
    · exact .inl n1
    · exact .inr ⟨f, (up U f n1).le⟩
  · rcases k1 with k1 | ⟨-, k1⟩
    · exact absurd (k1 ▸ fX) ninf_not_fin
    obtain ⟨f, k3⟩ := n2 z fz k1
    rcases k2 with k2 | ⟨-, k2⟩
    · exact absurd (k2 ▸ f) pinf_not_fin
    · exact absurd k2 (not_lt.2 k3)
  · have := up z fz (by rw [k]; exact hN)
    exact absurd k this.ne'

/-- The ends on the far pairs. -/
private theorem far_encl {x y : Binary64} (hf : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))) :
    EnclX (ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat)
      (ExecFloat.Binary.ofNatBits (upW (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).toNat)
      (norm (val x) (val y)) := by
  obtain ⟨-, -, X, hX, wX, fX, X0, -, X2, -, z0, z1⟩ := far_spec hf
  have hl0 := lo_le_hi (wAbs x) (wAbs y)
  generalize norm (val x) (val y) = N at *
  generalize hiW (wAbs x) (wAbs y) = h at *
  generalize loW (wAbs x) (wAbs y) = l at *
  have hh := (word_pos fX X0).2
  by_cases hl : l.toNat = 0
  · rw [up_zero hl, ← hX, z0 hl]
    exact ⟨encl_self fX, fun h => absurd rfl h, fun _ _ h => absurd h X0.ne',
      fun h => absurd h (not_lt.2 X0.le)⟩
  · rw [up_pos hl (by omega) (by omega), ← hX, ← wX]
    exact encl_next fX X0 (z1 hl) X2

/-- **A strict enclosure**, given a slow program that gives one. -/
theorem farInFn_spec {slow : Fn2DI} (hS : HypotSpec64In slow.run) (slowName name : String) :
    HypotSpec64In (farInFn slow slowName name).run := by
  obtain ⟨hin, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hS
  have off : ∀ {x y : Binary64}, ¬ isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) →
      (farInFn slow slowName name).run x y = slow.run x y := fun h => by
    rw [farInFn_run]; exact ite_eq_right h
  refine ⟨fun x y fx fy => ?_, ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩,
    ⟨fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩⟩
  · by_cases hf : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))
    · rw [farInFn_run, ite_eq_left hf]; exact far_encl hf
    · rw [off hf]; exact hin x y fx fy
  · dsimp only; rw [off fun hf => (far_off hf).1 h]; exact a1 x y h
  · dsimp only; rw [off fun hf => (far_off hf).2.1 h]; exact a2 x y h h'
  · dsimp only; rw [off fun hf => (far_off hf).2.2 ⟨hx, hy⟩]; exact a3 x y fx fy hx hy
  · dsimp only; rw [off fun hf => (far_off hf).1 h]; exact b1 x y h
  · dsimp only; rw [off fun hf => (far_off hf).2.1 h]; exact b2 x y h h'
  · dsimp only; rw [off fun hf => (far_off hf).2.2 ⟨hx, hy⟩]; exact b3 x y fx fy hx hy

end Mathri.Hypot.F64
