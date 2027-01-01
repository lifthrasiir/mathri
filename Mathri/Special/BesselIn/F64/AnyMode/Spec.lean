/-
The models of the binary64 `i0`, `i1`, `i2` in a directed mode (`iM`) against the functions: NaN, or within an ulp (`iM_near`), and the promise
of a program that tries them (`try_near`, `try_ends`, `try_zero`).
-/
module

public import Mathri.Special.BesselIn.F64.AnyMode.Fn
public import Mathri.Special.BesselIn.F64.Range
public import Mathri.Promise.Try
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.BesselI Mathri.Special.BesselI.F64
  Mathri.Special.BesselIn.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn nm wOne)

set_option exponentiation.threshold 2000

/-! ## Trying a program -/

section
variable {f g : Binary64 → Binary64} {m : Mode}

/-- `g` in the directed modes where it is not NaN, `f` elsewhere. -/
def tryF (m : Mode) (f g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (g x) = false then g x else f x

theorem try_near {R : ℝ → ℝ} (hf : Near64 R f 0)
    (hg : m ≠ .nearest → ∀ x, Fin64 x → ExecFloat.Binary.isNaN (g x) = true ∨ Close64 (g x) (R (val x)) 0) : Near64 R (tryF m f g) 0 := by
  intro x fx
  unfold tryF
  split_ifs with h
  · rcases hg h.1 x fx with c | c
    · rw [c] at h; exact absurd h.2 (by decide)
    · exact c
  · exact hf x fx

theorem try_ends {p n : Binary64} (hf : Ends64 f p n) (hn : ∀ x, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (g x) = true)
    (hi : g inf64 = p) (hni : g ninf64 = n) : Ends64 (tryF m f g) p n := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩ <;> unfold tryF
  · rw [ite_eq_right (fun h => by rw [hn x hx] at h; exact absurd h.2 (by decide))]; exact hf.1 x hx
  · rw [hi, hf.2.1, ite_self]
  · rw [hni, hf.2.2, ite_self]

theorem try_zero (hf : Zero64 f) (hg : ∀ x, Fin64 x → val x = 0 → g x = x) : Zero64 (tryF m f g) := by
  intro x fx h0
  unfold tryF
  rw [hg x fx h0, hf x fx h0, ite_self]

theorem directed (hm : m.InC) (h : m ≠ .nearest) : m = .down ∨ m = .up ∨ m = .towardZero := hm.resolve_left h

end

variable {T E : List (BitVec 64)} {n : ℕ} {x : Binary64}

/-- What the program of the directed modes needs of a table: its rows, and their rounding errors in any mode. -/
structure TabM (T : List (BitVec 64)) (n : ℕ) : Prop where
  ok : TabOK T n
  rows : rowsMOK T 32784 47 3 115 = true
  far : farMOK T 115 = true

theorem c0 {z : Binary64} {r : ℝ} (h : Fin64 z ∧ |val z - r| ≤ ulp r) : Close64 z r 0 :=
  .inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- A window of words. -/
theorem win {u lo hi : BitVec 64} (h : lo.toNat ≤ hi.toNat) : (u - lo).toNat < (hi - lo).toNat ↔ lo.toNat ≤ u.toNat ∧ u.toNat < hi.toNat := by
  have := u.isLt; have := lo.isLt; have := hi.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega

/-! ## The main path -/

/-- The row of `3 + a`. -/
theorem rowM_spec (m : Mode) (hT : TabM T n) {a : Binary64} (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 31) :
    let P := dirPM m T (ixY 47 0x8010#32 (ExecFloat.Binary.add (d64 w3) a m)) a
    Pr P.1 P.2 (2 ^ sg n * lapI n 0 (val a)) (182 / 2 ^ 62) (1 / 2 ^ 8) ∧ 1 / 2 ^ 10 ≤ 2 ^ sg n * lapI n 0 (val a) ∧
      2 ^ sg n * lapI n 0 (val a) ≤ 2 ^ 16 := by
  obtain ⟨f3, v3⟩ := k3
  have h := rowsYM m baseI hT.ok.rows hT.rows (lapI_lip (sg n) n) (fun x _ => mul_pos (by positivity) (lapI_pos n x)) fa a0 f3 v3 (by norm_num)
    (by norm_num) base_lo (by
      have p : 0 ≤ ((3 : ℕ) : ℝ) + val a := by push_cast; linarith only [a0]
      have b : |val (d64 w3) + val a| ≤ 34 := by rw [v3, abs_of_nonneg p]; push_cast; linarith only [a1]
      obtain ⟨-, e⟩ := opM_add m f3 fa (b.trans (le_trans (by norm_num : (34 : ℝ) ≤ 2 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))))
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 := by norm_num
      have := abs_le_of_sub e
      have l := le_abs_self (val (ExecFloat.Binary.add (d64 w3) a m))
      refine lt_of_lt_of_le ?_ base_hi
      linarith only [this, l, b, t]) (a1.trans (by norm_num))
  exact ⟨h, (row_spec true hT.ok fa a0 a1).2⟩

/-- The pair of `2^σ·e^(-a)·I_n(a)`. -/
private theorem nearPM_spec (m : Mode) (hn : n ≤ 2) (hT : TabM T n) {a : Binary64} (fa : Fin64 a) (a2 : 1 / 2 ^ 31 ≤ val a) (a1 : val a ≤ 31) :
    Pr (nearPM m T n a).1 (nearPM m T n a).2 (val a ^ n * (2 ^ sg n * lapI n 0 (val a))) (204 / 2 ^ 62) (5 / 4 / 2 ^ 8) ∧
      1 / 2 ^ 90 ≤ val a ^ n * (2 ^ sg n * lapI n 0 (val a)) ∧ val a ^ n * (2 ^ sg n * lapI n 0 (val a)) ≤ 2 ^ 30 := by
  have a0' : 0 ≤ val a := le_trans (by positivity) a2
  obtain ⟨hP, p0, p1⟩ := rowM_spec m hT fa a0' a1
  generalize 2 ^ sg n * lapI n 0 (val a) = F at *
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) p0
  unfold nearPM
  dsimp only
  by_cases n0 : n = 0
  · simp only [n0, ite_true, pow_zero, one_mul]
    refine ⟨⟨hP.fp, hP.fq, hP.err.trans ?_, hP.lo.trans ?_⟩, le_trans (by norm_num) p0, p1.trans (by norm_num)⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) F0.le
    · exact mul_le_mul_of_nonneg_right (by norm_num) F0.le
  have p0' : 1 / 2 ^ 20 ≤ F := le_trans (by norm_num) p0
  have p1' : F ≤ 2 ^ 20 := p1.trans (by norm_num)
  by_cases n1 : n = 1
  · simp only [n1, one_ne_zero, ite_true, ite_false, pow_one]
    have h := hP.mulXM m fa (le_trans (by norm_num) a2) (a1.trans (by norm_num)) p0' p1' (by norm_num) (by norm_num)
    have V0 := mul_nonneg a0' F0.le
    refine ⟨⟨h.fp, h.fq, h.err.trans (le_of_eq (by norm_num)), h.lo.trans (mul_le_mul_of_nonneg_right (by norm_num) V0)⟩, ?_, ?_⟩
    · exact le_trans (by norm_num) (mul_le_mul a2 p0 (by positivity) a0')
    · exact (mul_le_mul a1 p1 F0.le (by norm_num)).trans (by norm_num)
  · obtain rfl : n = 2 := by omega
    simp only [two_ne_zero, OfNat.ofNat_ne_one, ite_false]
    have l2 : (1 / 2 ^ 31) * (1 / 2 ^ 31) ≤ val a * val a := mul_le_mul a2 a2 (by positivity) a0'
    have u2 : val a * val a ≤ 31 * 31 := mul_le_mul a1 a1 a0' (by norm_num)
    have aa : |val a| = val a := abs_of_nonneg a0'
    have ab : |val a * val a| = val a * val a := abs_of_nonneg (mul_nonneg a0' a0')
    have big : |val a * val a| ≤ 2 ^ 1000 := by
      rw [ab]; exact u2.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num) : (2 : ℝ) ^ 10 ≤ 2 ^ 1000))
    obtain ⟨g1, g3⟩ := opM_mul m fa fa big
    obtain ⟨g2, g4⟩ := prodM_err m fa fa (Ea := -31) (Eb := -31) (by rw [aa]; exact le_trans (by norm_num) a2) (by rw [aa]; exact le_trans (by norm_num) a2)
      (by norm_num) big
    rw [ab] at g3
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    rw [sq]
    generalize val a * val a = Y at *
    have Y0 : 0 ≤ Y := le_trans (by positivity) l2
    have h := hP.mulXWM m g1 g2 (Y := Y) (by rw [g4, add_sub_cancel, sub_self, abs_zero]; positivity) (by
        rw [g4, abs_sub_comm]
        have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 31 * (1 / 2 ^ 31) / 2 ^ 52 := by norm_num
        linarith only [g3, t, l2, this]) (le_trans (by norm_num) l2) (u2.trans (by norm_num)) p0' p1' (by norm_num)
      (by norm_num)
    have V0 := mul_nonneg Y0 F0.le
    refine ⟨⟨h.fp, h.fq, h.err.trans (le_of_eq (by norm_num)), h.lo.trans (mul_le_mul_of_nonneg_right (by norm_num) V0)⟩, ?_, ?_⟩
    · exact le_trans (by norm_num) (mul_le_mul l2 p0 (by positivity) Y0)
    · exact (mul_le_mul u2 p1 F0.le (by norm_num)).trans (by norm_num)

private theorem exp680 {a : ℝ} (h : a ≤ 680) : Real.exp a ≤ 2 ^ 982 := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 982), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have := Mathri.Real.log2_gt
  push_cast; linarith only [this, h]

/-- The last step with the sizes of the main path. -/
private theorem end_ok (hE : anyTabOK E = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {c p l a : Binary64} {Φ ε ν R : ℝ}
    (hP : Pr p l Φ ε ν) (e0 : ε ≤ 206 / 2 ^ 62) (n1 : ν ≤ 5 / 4 / 2 ^ 8) (fc : Fin64 c) {k : ℕ} (vc : val c = 2 ^ (-(k : ℤ))) (k1 : 1 ≤ k) (k2 : k ≤ 16)
    (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 680) (h0 : 1 / 2 ^ 90 ≤ Φ) (hR : Φ * (Real.exp (val a) * 2 ^ (-(k : ℤ))) = R) (hb : Φ * 2 ^ (-(k : ℤ)) ≤ 2 ^ 8 ∨ val a ≤ 31 ∧ Φ ≤ 2 ^ 30) :
    Close64 (expEndM E m c p l a) R 0 := by
  have K := two_zpow_pos (-(k : ℤ))
  have E1 : 1 ≤ Real.exp (val a) := Real.one_le_exp a0
  have Φ0 : 0 < Φ := lt_of_lt_of_le (by positivity) h0
  have K16 : (2 : ℝ) ^ (-16 : ℤ) ≤ 2 ^ (-(k : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have Kone : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have := endM_spec hE hm hP e0 n1 fc vc (by omega) fa (by rw [abs_of_nonneg a0]; linarith only [a1]) (Ea := -91) (Eb := -17)
    (by norm_num at h0 ⊢; linarith only [h0]) (by
      have := mul_le_mul E1 K16 (two_zpow_pos _).le (Real.exp_pos _).le
      norm_num at this ⊢; linarith only [this]) (by norm_num) (by norm_num) (by
      rcases hb with h | ⟨h, h'⟩
      · rw [show Φ * (Real.exp (val a) * 2 ^ (-(k : ℤ))) = Φ * 2 ^ (-(k : ℤ)) * Real.exp (val a) by ring]
        exact (mul_le_mul h (exp680 a1) (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by rw [← pow_add]))
      · have e : Real.exp (val a) ≤ 2 ^ 62 := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ 62), Real.log_pow]
          refine Real.exp_le_exp.2 ?_
          have := Mathri.Real.log2_gt
          push_cast; linarith only [this, h]
        have a := mul_le_mul e Kone K.le (by positivity)
        refine (mul_le_mul h' a (mul_pos (Real.exp_pos _) K).le (by positivity)).trans ?_
        rw [mul_one, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [hR] at this
  exact c0 this

/-- `1/a` in the mode. -/
theorem invM_near (m : Mode) {a : Binary64} (fa : Fin64 a) (h0 : 31 ≤ val a) (h1 : val a ≤ 2 ^ 58) :
    Fin64 (ExecFloat.Binary.div (d64 wOne) a m) ∧ ExecFloat.Binary.toNatBits (ExecFloat.Binary.div (d64 wOne) a m) < 2 ^ 63 ∧
      1 / 2 ^ 59 ≤ val (ExecFloat.Binary.div (d64 wOne) a m) ∧
      val (ExecFloat.Binary.div (d64 wOne) a m) ≤ 1 / 30 ∧ |val (ExecFloat.Binary.div (d64 wOne) a m) - 1 / val a| ≤ 67 / 64 / 2 ^ 57 := by
  have a0 : 0 < val a := by linarith only [h0]
  have i1 : 1 / val a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) h0
  have i0 : 1 / 2 ^ 58 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  have ip : 0 < 1 / val a := by positivity
  obtain ⟨fr, e⟩ := divM_err (m := m) kO.1 fa a0.ne' (by
    rw [kO.2, abs_of_pos ip]; exact i1.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ))))
  rw [kO.2, abs_of_pos ip] at e
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 100 := by norm_num [η]
  rw [hu] at e
  set r := ExecFloat.Binary.div (d64 wOne) a m
  generalize 1 / val a = i at *
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have r0 : 1 / 2 ^ 59 ≤ val r := by norm_num at *; linarith only [e1, i0, hη]
  refine ⟨fr, ?_, r0, ?_, e.trans ?_⟩
  · by_contra hc
    have := (val_word_sign _ fr).2.1 (not_lt.1 hc)
    have p : (0 : ℝ) < 1 / 2 ^ 59 := by positivity
    linarith only [this, r0, p]
  · norm_num at *; linarith only [e2, i1, hη]
  · norm_num at *; linarith only [i1, hη]

/-- `1/A`, as `farVM_spec` takes it. -/
theorem invM_err (m : Mode) {A : Binary64} (fA : Fin64 A) (h0 : 1 ≤ val A) :
    Fin64 (ExecFloat.Binary.div (d64 wOne) A m) ∧
      |val (ExecFloat.Binary.div (d64 wOne) A m) - 1 / val A| ≤ |1 / val A| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have A0 : 0 < val A := by linarith only [h0]
  obtain ⟨fr, e⟩ := divM_err (m := m) kO.1 fA A0.ne' (by
    rw [kO.2, abs_of_pos (by positivity)]
    exact ((div_le_one A0).2 h0).trans (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  rw [kO.2] at e
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [hu] at e
  exact ⟨fr, e.trans (by linarith only [hη])⟩

/-- The pair at `A`, `u ≈ 1/a`. -/
theorem farPM_spec (m : Mode) (hn : n ≤ 2) (hT : TabM T n) {A u : Binary64} (fA : Fin64 A) (h0 : 1 ≤ val A) (h1 : val A ≤ 2 ^ 540)
    (fu : Fin64 u) (us : ExecFloat.Binary.toNatBits u < 2 ^ 63) (u0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (u1 : val u ≤ 1 / 30) {a : ℝ} (ha : 31 ≤ a)
    (hu : |val u - 1 / a| ≤ 67 / 64 / 2 ^ 57) :
    Pr (farVM m T 115 A (ExecFloat.Binary.div (d64 wOne) A m) u).1 (farVM m T 115 A (ExecFloat.Binary.div (d64 wOne) A m) u).2
        (2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) / √(val A)) (180 / 2 ^ 62) (1 / 2 ^ 8 + 1 / 2 ^ 43) ∧
      1 / 2 ^ 81 ≤ 2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) ∧ 2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) ≤ 33 / 32 * 2 ^ 20 := by
  have a0 : 0 < a := by linarith only [ha]
  obtain ⟨fr, vr⟩ := invM_err m fA h0
  exact farVM_spec m hT.ok.far hT.far (κI_ok n) (κI_pos n) fA h0 h1 fr vr fu us u0 u1 (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) ha).trans (by norm_num)) hu (serI ha hn)
    (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 a0) (mul_pos (pow_pos a0 n) (lapI_pos n a))))

private theorem e680 : wordAbs w680.toNat = 680 := by unfold wordAbs w680; norm_num
private theorem em480 : wordAbs wm480.toNat = 2 ^ (-480 : ℤ) := by unfold wordAbs wm480; norm_num
private theorem em540 : wordAbs wm540.toNat = 2 ^ (-540 : ℤ) := by unfold wordAbs wm540; norm_num

/-- **The main path.** -/
private theorem mainM_spec (hE : anyTabOK E = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 2) (hT : TabM T n) (fx : Fin64 x)
    (h0 : 1 / 2 ^ 30 ≤ |val x|) (h1 : |val x| ≤ 680) :
    Close64 (mainM m T E n (bw x &&& 0x7fffffffffffffff#64) (ExecFloat.Binary.abs x)) (iR n |val x|) 0 := by
  have fa := abs_fin fx
  have va := val_abs fx
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  unfold mainM
  rw [← va] at h0 h1 c1 c2 ⊢
  set a := ExecFloat.Binary.abs x
  have a0 : 0 ≤ val a := le_trans (by positivity) h0
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
  · rw [ite_eq_left h]
    obtain ⟨hP, p0, p1⟩ := nearPM_spec m hn hT fa (le_trans (by norm_num) h0) (c1 h)
    refine end_ok hE hm hP (by norm_num) le_rfl (kS hn).1 (k := sg n) (kS hn).2 (by unfold sg; split <;> norm_num) (by unfold sg; split <;> norm_num)
      fa a0 h1 p0 ?_ (.inr ⟨c1 h, p1⟩)
    rw [iR_eq_lap, zpow_neg, zpow_natCast]; field_simp
  · rw [ite_eq_right h]
    dsimp only
    have h31 := c2 h
    obtain ⟨fr, rs, r0, r1, r2⟩ := invM_near m fa h31 (h1.trans (by norm_num))
    obtain ⟨hP, w0, w1⟩ := farPM_spec m hn hT fa (by linarith only [h31]) (h1.trans (by norm_num)) fr rs (.inr r0) r1 h31 r2
    have A0 : 0 < val a := by linarith only [h31]
    have s0 : 0 < √(val a) := Real.sqrt_pos.2 A0
    have s1 : √(val a) ≤ 2 ^ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, h1.trans (by norm_num)⟩
    have s2 : 1 ≤ √(val a) := Real.one_le_sqrt.2 (by linarith only [h31])
    have P1 := (div_le_self (le_trans (by positivity) w0) s2).trans w1
    have P0 : 1 / 2 ^ 90 ≤ 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val a) := by
      rw [le_div_iff₀ s0]
      exact (mul_le_mul_of_nonneg_left s1 (by positivity)).trans (le_trans (by norm_num) w0)
    refine end_ok hE hm hP (by norm_num) (by norm_num) kF.1 (k := 16) kF.2 (by norm_num) le_rfl fa a0 h1 P0 ?_ (.inl ?_)
    · rw [iR_eq_lap]; push_cast; norm_num; field_simp
    · norm_num at P1 ⊢; linarith only [P1]

/-! ## The ends -/

theorem nanOfW : ExecFloat.Binary.isNaN (ofW wNaN) = true := by decide +kernel

theorem topW_fin {u : BitVec 64} (h : u.toNat < wInf.toNat) : topW u = if wOv.toNat ≤ u.toNat then wInf else wNaN := by
  unfold topW
  have e1 : wOv.toNat = 0x4086600000000000 := rfl
  have e2 : wInf.toNat = 0x7ff0000000000000 := rfl
  have e3 : (wInf - wOv + 1#64).toNat = 0x3f69a00000000001 := rfl
  have := u.isLt
  rw [BitVec.toNat_sub, e1, e3]
  rw [e2] at h
  by_cases hc : 0x4086600000000000 ≤ u.toNat
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem topW_nan {u : BitVec 64} (h : wInf.toNat < u.toNat) (h' : u.toNat < 2 ^ 63) : topW u = wNaN := by
  unfold topW
  have e1 : wOv.toNat = 0x4086600000000000 := rfl
  have e2 : wInf.toNat = 0x7ff0000000000000 := rfl
  have e3 : (wInf - wOv + 1#64).toNat = 0x3f69a00000000001 := rfl
  rw [BitVec.toNat_sub, e1, e3]
  rw [e2] at h
  rw [ite_eq_right (by omega)]

/-- `a²/8` as a pair, and with an ulp. -/
private theorem sq8_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (fx : Fin64 x) (h0 : (2 : ℝ) ^ (-480 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 30)
    {R : ℝ} (hR : |val x ^ 2 / 8 - R| ≤ 1 / 2 ^ 60 * R) :
    let X := ExecFloat.Binary.mul x (d64 w8th) m
    let y := ExecFloat.Binary.mul X x m
    Close64 (fixDD m y (ExecFloat.Binary.fma X x (-y) m)) R 0 := by
  intro X y
  have A0 : 0 < |val x| := (two_zpow_pos _).trans_le h0
  have t3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  have lo : (2 : ℝ) ^ (-483 : ℤ) ≤ |val x| * (1 / 8) := by
    rw [show (-483 : ℤ) = -480 + -3 by norm_num, zpow_add₀ (by norm_num), t3]; exact mul_le_mul_of_nonneg_right h0 (by norm_num)
  have lx : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-483 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fX', vX'⟩ := mul_two fx k8.1 k8.2 (by
      have : (2 : ℝ) ^ (-483 : ℤ) ≤ 2 ^ (-480 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact lx.trans (this.trans h0)) (by rw [t3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; exact lx.trans lo) (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  obtain ⟨fX, vX⟩ : Fin64 X ∧ val X = val x * (1 / 8) := by
    have := mulM_exact m fx k8.1 (by
      rw [k8.2, t3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ))
      have : (1 : ℝ) / 2 ^ 30 ≤ 1 := by norm_num
      linarith only [h1, this, A0]) (by rw [k8.2, ← vX']; exact onGrid_val fX')
    rwa [k8.2, t3] at this
  have aX : |val X| = |val x| * (1 / 8) := by rw [vX, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have pb : |val X * val x| ≤ 2 ^ 1000 := by
    rw [abs_mul, aX]
    refine le_trans ?_ one
    have := mul_le_mul h1 h1 A0.le (by positivity)
    have c : (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) ≤ 1 := by norm_num
    linarith only [this, c]
  obtain ⟨fy, ky⟩ := opM_mul m fX fx pb
  obtain ⟨fe, ve⟩ := prodM_err m fX fx (Ea := -483) (Eb := -480) (by rw [aX]; exact lo) h0 (by norm_num) pb
  have ep : val X * val x = val x ^ 2 / 8 := by rw [vX]; ring
  rw [ep] at ky ve
  have V : 2 ^ (-963 : ℤ) ≤ val x ^ 2 / 8 := by
    have := mul_le_mul h0 lo (two_zpow_pos _).le A0.le
    rw [← zpow_add₀ (by norm_num)] at this
    rw [show val x ^ 2 / 8 = |val x| * (|val x| * (1 / 8)) by rw [← sq_abs]; ring]
    exact this
  have V0 : 0 < val x ^ 2 / 8 := (two_zpow_pos _).trans_le V
  have Vb : val x ^ 2 / 8 ≤ 1 := by
    rw [← sq_abs]
    have := mul_le_mul h1 h1 A0.le (by positivity)
    have c : (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) ≤ 1 := by norm_num
    linarith only [this, c]
  rw [abs_of_pos V0] at ky
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 30 * 2 ^ (-963 : ℤ) := by norm_num
  have z1 : 2 * (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-963 : ℤ) := by norm_num
  have R0 : 0 < R := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60) (not_lt.1 hc)
    linarith only [(abs_le.1 hR).2, this, V0, not_lt.1 hc]
  generalize val x ^ 2 / 8 = v at *
  generalize (2 : ℝ) ^ (-963 : ℤ) = Z at *
  have z0 : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
  have ky' : |val y - v| ≤ 1 / 2 ^ 20 * v := by linarith only [ky, tn, V, V0]
  obtain ⟨k1, k2⟩ := abs_le.1 ky'
  have y0 : 0 < val y := by linarith only [k1, V0]
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  refine c0 (fixDD_faithful hm fy fe ?_ ?_ ?_ ?_ ?_)
  · rw [abs_of_pos y0]; linarith only [k1, z1, V, V0]
  · rw [abs_of_pos y0]; refine le_trans (b := 2) (by linarith only [k2, Vb]) ?_
    rw [show (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 999 * 2 by norm_cast]
    have : (1 : ℝ) ≤ 2 ^ 999 := one_le_pow₀ (by norm_num)
    linarith only [this]
  · rw [ve, abs_sub_comm, abs_of_pos y0]; linarith only [ky', k1, V0]
  · rw [abs_of_pos R0]; linarith only [r2, z1, V, R0]
  · rw [ve, add_sub_cancel, abs_of_pos R0]; refine hR.trans (mul_le_mul_of_nonneg_right (by norm_num) R0.le)

theorem one_ok : Fin64 (ofW wOneB) ∧ val (ofW wOneB) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (ofW wOneB) = _ from v]; push_cast; rfl⟩

theorem zero_ok : Fin64 (ofW 0#64) ∧ val (ofW 0#64) = 0 := sp64_zero64

/-- `x/2` in any mode, for small `x`. -/
theorem half_spec (m : Mode) (fx : Fin64 x) (h1 : |val x| ≤ 1 / 2 ^ 30) {R : ℝ} (hR : |val x / 2 - R| ≤ 1 / 2 ^ 55 * |val x|)
    (hR2 : |val x / 2 - R| ≤ |val x| * |val x|) :
    Close64 (ExecFloat.Binary.mul x (d64 wHalf) m) R 0 := by
  have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  have x0 := abs_nonneg (val x)
  have hb : |val x * val (d64 wHalf)| ≤ 2 ^ (1023 : ℤ) := by
    rw [kH.2, e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine le_trans ?_ (one_le_zpow₀ (by norm_num) (by norm_num) : (1 : ℝ) ≤ 2 ^ (1023 : ℤ))
    have : (1 : ℝ) / 2 ^ 30 ≤ 1 := by norm_num
    linarith only [h1, this, x0]
  obtain ⟨f, v⟩ := mulM_spec m fx kH.1 hb
  rw [kH.2, e, mul_one_div] at v
  refine c0 ⟨f, ?_⟩
  rw [v]
  by_cases hx : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|
  · obtain ⟨f', v'⟩ := mul_two fx kH.1 kH.2 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hx) (by
      rw [abs_mul, abs_of_pos (two_zpow_pos _), show (-1022 : ℤ) = -1021 + -1 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right hx (two_zpow_pos _).le) le_rfl
    rw [e, mul_one_div] at v'
    rw [roundAtM_of_onGrid m (v' ▸ onGrid_val f')]
    have := ulp_ge R
    have hr' : |val x| ≤ 201 / 100 * |R| := by
      have a := abs_sub_abs_le_abs_sub (val x / 2) R
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a
      have b : (1 : ℝ) / 2 ^ 55 ≤ 1 / 1000 := by norm_num
      have c := mul_le_mul_of_nonneg_right b x0
      linarith only [a, c, hR]
    have hR' := hR.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
    norm_num at this hR' ⊢; linarith only [hR', this, abs_nonneg R]
  · have hx := not_le.1 hx
    obtain ⟨M, E, hM, -, hE⟩ := onGrid_val fx
    obtain ⟨k, hk⟩ : ∃ k : ℤ, val x = k * 2 ^ (-1074 : ℤ) := by
      refine ⟨M * 2 ^ (E + 1074).toNat, ?_⟩
      rw [hM]; push_cast
      rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]; congr 2; ring
    have p0 := two_zpow_pos (-1074)
    have kb : |k| < 2 ^ 53 := by
      rw [hk, abs_mul, abs_of_pos p0, show (-1021 : ℤ) = 53 + -1074 by norm_num, zpow_add₀ (by norm_num)] at hx
      have := lt_of_mul_lt_mul_right hx p0.le
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    have sq : |val x| * |val x| ≤ 2 ^ (-1074 : ℤ) / 2 := by
      have a : |val x| ≤ 2 ^ (-600 : ℤ) := hx.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      refine (mul_le_mul a a x0 (two_zpow_pos _).le).trans ?_
      rw [← zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-1074 : ℤ) / 2 = 2 ^ (-1075 : ℤ) by
        rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have rd : |Model.roundAt fmt (val x / 2) m - val x / 2| ≤ 2 ^ (-1074 : ℤ) / 2 := by
      rw [hk]
      have kb' := abs_lt.1 kb
      have g0 := onGrid_of_int (k / 2) (-1074) (by rw [abs_lt]; omega) le_rfl
      have g1 := onGrid_of_int ((k + 1) / 2) (-1074) (by rw [abs_lt]; omega) le_rfl
      have q0 : ((k / 2 : ℤ) : ℝ) * 2 ≤ k := by exact_mod_cast (by omega : k / 2 * 2 ≤ k)
      have q1 : (k : ℝ) ≤ ((k + 1) / 2 : ℤ) * 2 := by exact_mod_cast (by omega : k ≤ (k + 1) / 2 * 2)
      have q2 : (((k + 1) / 2 : ℤ) : ℝ) * 2 ≤ k + 1 := by exact_mod_cast (by omega : (k + 1) / 2 * 2 ≤ k + 1)
      have q3 : (k : ℝ) ≤ (k / 2 : ℤ) * 2 + 1 := by exact_mod_cast (by omega : k ≤ k / 2 * 2 + 1)
      generalize (2 : ℝ) ^ (-1074 : ℤ) = μ at *
      have r0 := mul_le_mul_of_nonneg_right q0 p0.le
      have r1 := mul_le_mul_of_nonneg_right q1 p0.le
      have r2 := mul_le_mul_of_nonneg_right q2 p0.le
      have r3 := mul_le_mul_of_nonneg_right q3 p0.le
      obtain ⟨b0, b1⟩ := roundAtM_between (z := k * μ / 2) m g0 g1 (by linarith only [r0]) (by linarith only [r1])
      rw [abs_le]; constructor <;> linarith only [b0, b1, r0, r1, r2, r3]
    have a := abs_sub_le (Model.roundAt fmt (val x / 2) m) (val x / 2) R
    exact a.trans ((add_le_add rd (hR2.trans sq)).trans (by rw [add_halves]; exact ulp64_ge_min R))

/-! ## Together -/

/-- **`i0`, `i1`, `i2` in a directed mode**: NaN, or within an ulp. -/
theorem iM_near (hE : anyTabOK E = true) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hn : n ≤ 2) (hT : TabM T n) (fx : Fin64 x) :
    ExecFloat.Binary.isNaN (iM m T E n x) = true ∨ Close64 (iM m T E n x) (iR n (val x)) 0 := by
  have hu : (bw x &&& 0x7fffffffffffffff#64).toNat < wInf.toNat := fin_lt fx
  obtain ⟨o1, o2⟩ := cmpW fx (c := wOv) (by decide) eOv
  obtain ⟨t1, t2⟩ := cmpW fx (c := wT) (by decide) eT
  obtain ⟨m1, m2⟩ := cmpW fx (c := w680) (by decide) e680
  have x0 := abs_nonneg (val x)
  unfold iM
  dsimp only
  rw [ofW_abs]
  simp only [win (show wT.toNat ≤ w680.toNat by decide)]
  by_cases h : wT.toNat ≤ (bw x &&& 0x7fffffffffffffff#64).toNat ∧ (bw x &&& 0x7fffffffffffffff#64).toNat < w680.toNat
  · rw [ite_eq_left h]
    right
    have r := mainM_spec hE hm hn hT fx (t2 (not_lt.2 h.1)) (m1 h.2)
    by_cases n1 : n = 1
    · subst n1; rw [ite_eq_left rfl]; exact signed fx iR_odd r
    · rw [ite_eq_right n1, iR_even (by omega)]; exact r
  rw [ite_eq_right h]
  unfold edgeM
  dsimp only
  rw [topW_fin hu]
  by_cases ht : (bw x &&& 0x7fffffffffffffff#64).toNat < wT.toNat
  · simp only [ite_eq_left ht]
    have a1 := t1 ht
    obtain ⟨l, r⟩ := iR_small n x0 (a1.trans (by norm_num))
    have a2 : |val x| ^ 2 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) := by rw [sq]; exact mul_le_mul a1 a1 x0 (by positivity)
    by_cases n0 : n = 0
    · rw [ite_eq_left n0]
      right
      subst n0
      norm_num [Nat.factorial] at l r a2
      refine c0 ⟨one_ok.1, ?_⟩
      rw [one_ok.2, iR_even (.inl rfl)]
      have := ulp_ge (iR 0 |val x|)
      rw [abs_of_pos (by linarith only [l] : 0 < iR 0 |val x|)] at this
      norm_num at this ⊢
      rw [abs_le]; constructor <;> linarith only [l, r, a2, this]
    rw [ite_eq_right n0]
    by_cases n1 : n = 1
    · rw [ite_eq_left n1, ofW_bw]
      right
      subst n1
      rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at l r
      have k1 : |iR 1 |val x| - |val x| / 2| ≤ |val x| / 2 * (|val x| ^ 2 / 2) := by rw [abs_le]; constructor <;> linarith only [l, r, mul_nonneg x0 (sq_nonneg |val x|)]
      have e2 : |val x / 2 - iR 1 (val x)| = |iR 1 |val x| - |val x| / 2| := by
        rcases le_total 0 (val x) with h | h
        · rw [abs_of_nonneg h, abs_sub_comm]
        · rw [abs_of_nonpos h, iR_odd, abs_sub_comm, ← abs_neg]; congr 1; ring
      have k2 := mul_le_mul_of_nonneg_left a2 x0
      have k3 := mul_le_mul_of_nonneg_left (a1.trans (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1)) (mul_nonneg x0 x0)
      refine half_spec m fx a1 ?_ ?_
      · rw [e2]; refine k1.trans ?_; norm_num at k2 ⊢; linarith only [k2, x0]
      · rw [e2]; refine k1.trans ?_; linarith only [k3, mul_nonneg x0 x0]
    · obtain rfl : n = 2 := by omega
      rw [ite_eq_right n1, iR_even (.inr rfl)]
      obtain ⟨p1, p2⟩ := cmpW fx (c := wm540) (by decide) em540
      obtain ⟨q1, q2⟩ := cmpW fx (c := wm480) (by decide) em480
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial], show |val x| ^ 2 / 2 ^ 2 / 2 = |val x| ^ 2 / 8 by ring] at l r
      have s0 : 0 ≤ |val x| ^ 2 := sq_nonneg _
      by_cases h5 : (bw x &&& 0x7fffffffffffffff#64).toNat < wm540.toNat
      · rw [ite_eq_left h5]
        right
        refine c0 ⟨zero_ok.1, ?_⟩
        rw [zero_ok.2, zero_sub, abs_neg, abs_of_nonneg (by linarith only [l, s0])]
        refine le_trans ?_ (ulp64_ge_min _)
        have b := mul_le_mul (p1 h5) (p1 h5) x0 (two_zpow_pos _).le
        rw [← zpow_add₀ (by norm_num), ← sq] at b
        have c : (2 : ℝ) ^ (-540 + -540 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have d := mul_le_mul_of_nonneg_left (a2.trans (by norm_num : (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) ≤ 1)) s0
        linarith only [r, b, c, d, s0]
      rw [ite_eq_right h5]
      by_cases h4 : (bw x &&& 0x7fffffffffffffff#64).toNat < wm480.toNat
      · rw [ite_eq_left h4]; exact .inl nanOfW
      · rw [ite_eq_right h4, ofW_bw]
        right
        have d := mul_le_mul_of_nonneg_left a2 s0
        refine sq8_spec hm fx (q2 h4) a1 ?_
        rw [← sq_abs (val x), abs_le]
        have c : (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) = 1 / 2 ^ 60 := by norm_num
        rw [c] at d
        have l' := mul_le_mul_of_nonneg_left l (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
        constructor <;> linarith only [l, l', r, d, s0]
  · simp only [ite_eq_right ht]
    by_cases ho : wOv.toNat ≤ (bw x &&& 0x7fffffffffffffff#64).toNat
    · rw [ite_eq_left ho]
      have B := big (iR_big hn (o2 (not_lt.2 ho)))
      right
      by_cases n0 : n = 0
      · rw [ite_eq_left n0, iR_even (.inl n0)]; exact B
      rw [ite_eq_right n0]
      by_cases n1 : n = 1
      · subst n1
        rw [ite_eq_left rfl]
        have := signed fx iR_odd B
        rw [show bw (ofW wInf) = wInf by decide +kernel] at this
        rwa [show wInf ||| (bw x &&& wSgn) = wInf ^^^ (bw x &&& wSgn) by
          rw [sgnU]; split_ifs <;> decide]
      · rw [ite_eq_right n1, iR_even (by omega)]; exact B
    · rw [ite_eq_right ho]
      left
      split_ifs
      · exact nanOfW
      · rw [sgnU]; split_ifs <;> decide +kernel
      · exact nanOfW

end Mathri.Special.BesselIn.F64.AnyMode
