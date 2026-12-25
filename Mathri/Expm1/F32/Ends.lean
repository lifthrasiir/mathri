/-
The binary32 `expm1`, `exp2m1` and `exp10m1` `p0` programs on the kernel in binary64 arithmetic of
`Mathri.Expm1.F32.Wide`, in round-to-nearest (`wideP0Fn`). Outside the kernel's range the result comes
from a few selects in place, since a cold call runs lane by lane in SPMD code; only the few inputs next
to the overflow that the kernel does not take call a program of every input, `slow`.

* `wideP0Fn_run`: the program is `Mathri.FastM.fastFn` in front of `offFn`, which is only a device of
  the proof;
* `offFn_spec`: `offFn` is faithful with the family's ends (`FaithEnds`) when `slow` is;
* `tiny_mul`: `RN(x·c)`, `c ≈ log b`, the result next to `0`, is faithful.
-/
module

public import Mathri.Expm1.F32.Wide
public import Mathri.IR.ModeIn
public import Mathri.Expm1.Spec
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Special
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Whether the word of `|x|` is in `[lo, hi)`. -/
def inIR (lo hi : ℕ) : Exp [.f32] .bool :=
  .ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 lo)))
    (.word (BitVec.ofNat 32 (hi - lo)))

/-- `2^200`, whose rounding overflows. -/
def wOvf : ℕ := 0x4c70000000000000

/-- For a word of `|x|` in `[R.hi, p)` `slow`; below `R.lo` `RN(x·c)`; above, NaN for NaN, `-1` for a
negative `x` and `+∞` for a positive one. All but `slow` are selects, before the product, so that it
overflows only for the `+∞` of a finite `x` and is tiny only next to `0` (the flags). -/
def endsIR (R : Range) (c p : ℕ) (slow : Fn1) (slowName : String) : Exp [.f32] .f32 :=
  .note (.rem "Next to the overflow: the older program (cold).") <|
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.hi)))
      (.word (BitVec.ofNat 32 (p - R.hi)))) false)
    (slow.cold slowName (v# 0))
  -- a: [a, x]
  (.note (.rem "\nThe rest by selects: x*c next to 0, +inf from the overflow of 2^200*c.") <|
    .let_ "a" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  -- b: [b, a, x]
  (.let_ "b" (.ite (.ult (.bits (v# 1)) (.word 0x7f800000#32)) (.f64 wOvf) (.f64 wOne64))
  -- X: [X, b, a, x]
  (.let_ "X" (.ext (v# 2))
  -- m: [m, X, b, a, x]
  (.let_ "m" (.ite (.ult (v# 2) (.word (BitVec.ofNat 32 R.lo))) (v# 0) (v# 1))
  -- y: [y, m, X, b, a, x]
  (.let_ "y" (.rnd (.mul64 (v# 0) (.f64 c)))
  -- z: [z, y, m, X, b, a, x]
  (.note (.rem "\nInfinities and NaN as they are, -1 for a negative x far from 0.") <|
    .let_ "z" (.ite (.ult (.word 0x7f7fffff#32) (v# 4)) (v# 5) (v# 0))
    (.ite (.ult (.isub (.bits (v# 6)) (.word (BitVec.ofNat 32 (2 ^ 31 + R.lo)))) (.word (BitVec.ofNat 32 (0x7f800001 - R.lo))))
      (.ofBits (.word 0xbf800000#32)) (v# 0))))))))

/-- The kernel `ker` (on `[ux, x]`), rounded once, on the inputs of `R`; `endsIR` elsewhere. -/
def wideP0Fn (R : Range) (ker : Exp [.u32, .f32] .f64) (c p : ℕ)
    (slow : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, .ite (.expect (inIR R.lo R.hi) true) (.let_ "ux" (.bits (v# 0)) (.rnd ker))
    (endsIR R c p slow slowName)⟩

/-- `endsIR` with `slow` on the inputs of `R` too. -/
def offFn (R : Range) (c p : ℕ) (slow : Fn1) (slowName : String) :
    Fn1 :=
  ⟨slowName, .ite (inIR R.lo R.hi) slow.body (endsIR R c p slow slowName)⟩

/-- The program in round-to-nearest is `fastFn` in front of `offFn`. -/
theorem wideP0Fn_run {R : Range} (hm : R.mask = 0) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (c p : ℕ) (slow : Fn1) (slowName name : String) :
    (wideP0Fn R ker c p slow slowName name).run =
      (fastFn R ker (offFn R c p slow slowName) name).run := by
  funext x
  rw [← Fn1.runM_nearest, ← Fn1.runM_nearest, fastFn_runM .nearest R hK]
  unfold fastF Range.mag Fn1.runM wideP0Fn offFn inIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hm, ne_eq, not_true_eq_false, and_false, ite_false, hK]
  split_ifs with h
  · rfl
  · rfl

/-- `offFn` by the word of `x`. -/
theorem offFn_run {R : Range} (hR : R.ok) {p : ℕ} (hp : R.hi ≤ p ∧ p ≤ 0x7f800000)
    {c : ℕ} (hc : rndF (d64 wOvf * d64 c) = F32.inf32) (slow : Fn1) (slowName : String) (x : Binary32) :
    (offFn R c p slow slowName).run x =
      if R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < p then slow.run x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.lo then rndF (extF x * d64 c)
      else if 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 then x
      else if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then mone32 else F32.inf32 := by
  have hw := F32.bits32_lt x
  have hinf : ExecFloat.Binary.toNatBits x = 0x7f800000 → x = F32.inf32 := fun h => by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  obtain ⟨r1, r2, r3⟩ := hR
  obtain ⟨p1, p2⟩ := hp
  have e : (offFn R c p slow slowName).run x =
      if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - BitVec.ofNat 32 R.lo).toNat <
        (BitVec.ofNat 32 (R.hi - R.lo)).toNat then slow.run x
      else if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - BitVec.ofNat 32 R.hi).toNat <
        (BitVec.ofNat 32 (p - R.hi)).toNat then slow.run x
      else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 32 (2 ^ 31 + R.lo)).toNat <
        (BitVec.ofNat 32 (0x7f800001 - R.lo)).toNat then mone32
      else if (0x7f7fffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat then x
      else rndF ((if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (BitVec.ofNat 32 R.lo).toNat then extF x else
          if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < (0x7f800000#32).toNat then d64 wOvf
          else d64 wOne64) * d64 c) := by
    unfold Fn1.run Exp.eval offFn inIR endsIR Fn1.cold
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rfl
  rw [e]
  simp only [BitVec.toNat_sub, F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]
  generalize ExecFloat.Binary.toNatBits x = w at hw hinf ⊢
  split_ifs <;> first | (exfalso; omega) | with_reducible rfl | exact hc | (exact hinf (by omega))

/-- Faithful to `Y` on the finite inputs where `ov` does not hold, `+∞` where it does, and the ends common
to the three families. -/
def FaithEnds (Y : ℝ → ℝ) (ov : ℝ → Prop) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → ¬ ov (F32.val x) →
    F32.Fin32 (f x) ∧ |F32.val (f x) - Y (F32.val x)| ≤ F32.ulp (Y (F32.val x))) ∧
  (∀ x : Binary32, F32.Fin32 x → ov (F32.val x) → f x = F32.inf32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = F32.inf32 ∧ f F32.ninf32 = mone32 ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- **`offFn` is faithful** when `slow` is: `RN(x·c)` next to `0`, `-1` from `-R.hi` down, `+∞` from `p` on. -/
theorem offFn_spec {R : Range} (hR : R.ok) {p : ℕ} (hp : R.hi ≤ p ∧ p ≤ 0x7f800000)
    {c : ℕ} (hc : rndF (d64 wOvf * d64 c) = F32.inf32)
    {Y : ℝ → ℝ} {ov : ℝ → Prop} {slow : Fn1} (hS : FaithEnds Y ov slow.run)
    (hT0 : ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → rndF (extF x * d64 c) = x)
    (hT1 : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → |F32.val x| < F32.wordAbs32 R.lo →
      F32.Fin32 (rndF (extF x * d64 c)) ∧ |F32.val (rndF (extF x * d64 c)) - Y (F32.val x)| ≤ F32.ulp (Y (F32.val x)))
    (hneg : ∀ X : ℝ, X ≤ -F32.wordAbs32 R.hi → |-1 - Y X| ≤ F32.ulp (Y X))
    (hov : ∀ x : Binary32, F32.wordAbs32 p ≤ F32.val x → ov (F32.val x)) (hov' : ∀ X : ℝ, ov X → F32.wordAbs32 R.hi ≤ X)
    (slowName : String) : FaithEnds Y ov (offFn R c p slow slowName).run := by
  have key := offFn_run hR hp hc slow slowName
  obtain ⟨r1, r2, r3⟩ := id hR
  obtain ⟨p1, p2⟩ := id hp
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
  have low : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.lo →
      |F32.val x| < F32.wordAbs32 R.lo := fun x hx h => (F32.word_cmp32 hx r1).1 h
  have hi : ∀ {c : ℕ} (x : Binary32), F32.Fin32 x → 2 ^ 23 ≤ c → c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 →
      F32.wordAbs32 c ≤ |F32.val x| := fun {c} x hx hc h => by
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx hc
    rcases eq_or_lt_of_le h with h' | h'
    · exact (c2 h'.symm).ge
    · exact (c3 h').le
  have fin : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun x hx => by
    have h1 := F32.fin_ax hx
    rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at h1; exact h1
  have wpos : 0 < F32.wordAbs32 R.hi := lt_of_lt_of_le (by positivity) (F32.wordAbs32_bounds _).1
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h => ?_⟩
  · have hf := fin x hx
    rw [key]
    split_ifs with g1 g2 g3 g4
    · exact s1 x hx h
    · by_cases h0 : F32.val x = 0
      · rw [hT0 x hx h0, ← s6 x hx h0]; have := s1 x hx h; rw [s6 x hx h0] at this ⊢; exact this
      · exact hT1 x hx h0 (low x hx g2)
    · omega
    · have hle := (F32.val_word_sign x hx).2.1 g4
      have h1 := hi (c := R.hi) x hx (r1.trans r2.le) (by omega)
      rw [abs_of_nonpos hle] at h1
      obtain ⟨fm, vm⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      push_cast at vm
      rw [show mone32 = ExecFloat.Binary.ofNatBits 0xbf800000 from rfl, vm]
      exact ⟨fm, hneg _ (by linarith only [h1])⟩
    · have h0 := (F32.val_word_sign x hx).1 (by omega)
      have h1 := hi (c := p) x hx (by omega) (by omega)
      rw [abs_of_nonneg h0] at h1
      exact absurd (hov _ h1) h
  · have hf := fin x hx
    have h1 := hov' _ h
    have h0 : 0 < F32.val x := lt_of_lt_of_le wpos h1
    have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc; exact absurd ((F32.val_word_sign x hx).2.1 (by omega)) (not_le.2 h0)
    have hge : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.lo := fun hc => by
      have h2 := (F32.word_cmp32 hx (r1.trans r2.le)).1 (hc.trans r2)
      rw [abs_of_pos h0] at h2; exact absurd h1 (not_le.2 h2)
    rw [key]
    split_ifs with g1 g3 g4
    · exact s2 x hx h
    · omega
    · omega
    · rfl
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [key, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact hx
  · rw [key, show ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 by decide, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [key, show ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 by decide, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · have hz := F32.word_zero hx h
    rw [key, ite_eq_right (by omega), ite_eq_left (by omega)]; exact hT0 x hx h

/-- **Next to `0`** the product by an approximation `q` of `L` is faithful to `e^(L·x) - 1`. -/
theorem tiny_mul {w : ℕ} {q : ℚ} (hw : Fin64 (d64 w) ∧ val (d64 w) = q) {L : ℝ} (hq : |(q : ℝ) - L| ≤ 1 / 2 ^ 28)
    (hL : 69 / 100 ≤ L ∧ L ≤ 3) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hxa : |F32.val x| < 1 / 2 ^ 40) :
    F32.Fin32 (rndF (extF x * d64 w)) ∧
      |F32.val (rndF (extF x * d64 w)) - (Real.exp (L * F32.val x) - 1)| ≤ F32.ulp (Real.exp (L * F32.val x) - 1) := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  obtain ⟨fw, vw⟩ := hw
  obtain ⟨M, e, hMe, -, he⟩ := F32.onGrid_val hx
  have hX149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
    have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
      have : M ≠ 0 := by rintro rfl; exact h0 (by rw [hMe]; simp)
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
    rw [hMe, abs_mul, abs_of_pos (two_zpow_pos e)]
    have h1 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
    have h2 := mul_le_mul_of_nonneg_right hM1 (two_zpow_pos e).le
    linarith only [h1, h2]
  set X := F32.val x
  have hX0 := abs_nonneg X
  have hq3 : |(q : ℝ)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (q : ℝ) L
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hL.1)] at this
    linarith only [this, hq, hL.2]
  have hpr : |X * q| ≤ |X| * 4 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq3 hX0
  have fP : Fin64 (extF x * d64 w) := mul_fin fX fw (by
    rw [vX, vw]
    refine hpr.trans (le_trans ?_ (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)))
    norm_num at hxa ⊢; linarith only [hxa])
  have eP := roundAt_err (X * q)
  rw [← vX, ← vw, ← mul_val fP, vX, vw, u_val] at eP
  have hη : η ≤ |X| / 2 ^ 900 :=
    le_trans (by norm_num : (η : ℝ) ≤ 2 ^ (-149 : ℤ) / 2 ^ 900) (div_le_div_of_nonneg_right hX149 (by positivity))
  -- `X·q` against `X·L`, and `X·L` against `e^(X·L) - 1`
  have e1 : |X * q - L * X| ≤ |X| * (1 / 2 ^ 28) := by
    rw [show X * q - L * X = X * (q - L) by ring, abs_mul]; exact mul_le_mul_of_nonneg_left hq hX0
  have hLX : |L * X| = L * |X| := by rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hL.1)]
  have hLX1 := mul_le_mul_of_nonneg_right hL.2 hX0
  have hLX2 := mul_le_mul_of_nonneg_right hL.1 hX0
  have e2 : |Real.exp (L * X) - 1 - L * X| ≤ |X| * (1 / 2 ^ 36) := by
    refine (Real.abs_exp_sub_one_sub_id_le (by rw [hLX]; norm_num at hxa ⊢; linarith only [hLX1, hxa])).trans ?_
    rw [← sq_abs, hLX, sq]
    have h1 := mul_le_mul hLX1 (hLX1.trans (by linarith only [hxa] : 3 * |X| ≤ 3 * (1 / 2 ^ 40)))
      (by linarith only [hLX2, hX0]) (by linarith only [hX0])
    refine h1.trans ?_
    norm_num; linarith only [hX0]
  set Y := Real.exp (L * X) - 1
  have hYlo : 68 / 100 * |X| ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub (L * X) Y
    rw [abs_sub_comm (L * X), hLX] at this
    linarith only [this, e2, hLX2, hX0]
  have hYhi : |Y| ≤ 4 * |X| := by
    have := abs_sub_abs_le_abs_sub Y (L * X)
    rw [hLX] at this
    linarith only [this, e2, hLX1, hX0]
  have eY : |val (extF x * d64 w) - Y| ≤ 1 / 2 ^ 26 * |Y| := by
    have t1 := abs_sub_le (val (extF x * d64 w)) (X * q) Y
    have t2 := abs_sub_le (X * q) (L * X) Y
    rw [abs_sub_comm (L * X)] at t2
    linarith only [t1, t2, eP, hpr, hη, e1, e2, hYlo, hX0]
  obtain ⟨f, v⟩ := rnd_spec_max fP (by
    have := abs_sub_abs_le_abs_sub (val (extF x * d64 w)) Y
    rw [F32.posMax_eq]
    refine le_trans (by linarith only [this, eY, hYhi, hxa, hX0] : _ ≤ (1 : ℝ)) (by norm_num))
  refine ⟨f, ?_⟩
  rw [v]
  refine F32.faithful ?_
  have := F32.half_ulp_rel Y
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this
  linarith only [eY, this, abs_nonneg Y]

/-- `-1` is faithful to `Y ∈ (-1, -1 + 2^-25]`. -/
theorem neg_one_faithful {Y E : ℝ} (hY : Y = E - 1) (h0 : 0 ≤ E) (h1 : E ≤ 1 / 2 ^ 26) : |-1 - Y| ≤ F32.ulp Y := by
  have hu := F32.half_ulp_rel Y
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num, abs_of_nonpos (by linarith only [hY, h1])] at hu
  rw [show -1 - Y = -E by rw [hY]; ring, abs_neg, abs_of_nonneg h0]
  linarith only [hu, hY, h1, h0]

end Mathri.Expm1
