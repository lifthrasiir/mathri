/-
The reduction of the quick kernels of the binary64 `tgamma` and `lgamma` on
`-1.59 < x < 2.4`, to nearest, with no branch on the integer part:

    s = x + 1.5·2^47,  j = word(s) - (word(1.5·2^47) - 51)     x near (j - 51)/32, j < 128
    z = x - (s - 1.5·2^47)                                     exact, |z| ≤ 1/64
    i = j + 32·[j < 64] + 32·[j < 32] - 64                     the cell of y = x + [j < 64] + [j < 32]
    d₁ = j < 64 ? x : 1,  d₂ = j < 32 ? x + 1 : 1              Γ(x)·d₁·d₂ = Γ(y), 13/32 ≤ y < 77/32

The cell `i` is centred on `(i + 13)/32` (`Mathri.Lgamma.qC`): from `13/32`, so that `|x| ≤ π/2` is in the
domain. The program takes `i mod 64`, the index of its table.
-/
module

public import Mathri.Lgamma.F64.CR.FastDD
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.FastSum
import FloatLib.Floats.Formats.BinaryInterchange.Configured.MixedError.Rounding
import Mathri.F64.Word
import Mathri.Real.GammaBounds

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.5·2^47`. -/
def wQ47 : ℕ := 0x42e8000000000000

/-- `x + 1.5·2^47`. -/
def qSh (x : Binary64) : Binary64 := x + fw wQ47

/-- The index of `x`, from `0` at `-51/32`. -/
def qJ (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qSh x)) - BitVec.ofNat 64 (wQ47 - 51)

/-- `z`. -/
def qZ (x : Binary64) : Binary64 := x - (qSh x - fw wQ47)

private theorem half_of_nearest {a δ : ℝ} (h1 : |a| ≤ |a + δ|) (h2 : |a| ≤ |a - δ|) (hδ : 0 < δ) :
    |a| ≤ δ / 2 := by
  rcases abs_cases a with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases abs_cases (a + δ) with ⟨e1, h3⟩ | ⟨e1, h3⟩ <;>
    rcases abs_cases (a - δ) with ⟨e2, h4⟩ | ⟨e2, h4⟩ <;>
    linarith only [e, h, e1, h3, e2, h4, h1, h2, hδ]

/-- `X - T` is a binary64 value for `X` within a quarter of `|T|` of `T`. -/
theorem onGrid_sub_near {X T : ℝ} (hX : OnGrid X) (hT : OnGrid T) (h : T = 0 ∨ |X - T| ≤ |T| / 2) :
    OnGrid (X - T) := by
  rcases h with rfl | h
  · rwa [sub_zero]
  obtain ⟨d1, d2⟩ := abs_le.1 h
  rcases abs_cases T with ⟨e, h0⟩ | ⟨e, h0⟩
  · rw [← sterbenz hX hT (by linarith only [d2, e, h0]) (by linarith only [d1, e])]
    exact onGrid_roundAt _
  · have : X - T = -(-X - -T) := by ring
    rw [this, ← sterbenz (onGrid_neg hX) (onGrid_neg hT) (by linarith only [d1, e, h0])
      (by linarith only [d2, e])]
    exact onGrid_neg (onGrid_roundAt _)

/-- **The reduction.** -/
theorem qRed {x : Binary64} (h : (qJ x).toNat < 128) :
    Fin64 x ∧ |val x - (((qJ x).toNat : ℝ) - 51) / 32| ≤ 1 / 64 ∧ Fin64 (qZ x) ∧
      val (qZ x) = val x - (((qJ x).toNat : ℝ) - 51) / 32 := by
  set n := (qJ x).toNat with hn
  have hw := toNatBits_lt64 (qSh x)
  have hs : ExecFloat.Binary.toNatBits (qSh x) = wQ47 - 51 + n := by
    have : n = (ExecFloat.Binary.toNatBits (qSh x) + (2 ^ 64 - (wQ47 - 51))) % 2 ^ 64 := by
      rw [hn, qJ, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold wQ47; omega
    unfold wQ47 at this ⊢; omega
  have hsf : Fin64 (qSh x) := (fin_iff_word64 _).2 (by rw [hs]; unfold wQ47; omega)
  have p7 : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
  have hsv : val (qSh x) = ((6755399441055744 + ((n : ℤ) - 51) : ℤ) : ℝ) * 2 ^ (-5 : ℤ) := by
    have hv := val_word hsf (by rw [hs]; unfold wQ47; omega)
    rw [hs, ite_eq_left (by unfold wQ47; omega), one_mul,
      Nat.mod_eq_of_lt (by unfold wQ47; omega)] at hv
    rw [hv]
    unfold wordAbs wQ47
    rw [show (0x42e8000000000000 - 51 + n) / 2 ^ 52 = 1070 by omega,
      show 2 ^ 52 + (0x42e8000000000000 - 51 + n) % 2 ^ 52 = 6755399441055744 - 51 + n by omega,
      show (((1070 : ℕ) : ℤ) - 1075) = -5 by norm_num]
    congr 1
    have : ((6755399441055744 - 51 + n : ℕ) : ℤ) = 6755399441055744 + ((n : ℤ) - 51) := by omega
    exact_mod_cast this
  obtain ⟨hMf, hMv⟩ : Fin64 (fw wQ47) ∧ val (fw wQ47) = 6755399441055744 * 2 ^ (-5 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wQ47) (q := 6755399441055744 / 32) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v, p7]; push_cast; ring⟩
  have hxf : Fin64 x := (ExecFloat.Binary.isFinite_of_isFinite_add hsf).1
  have grid : ∀ i : ℤ, |i| < 2 ^ 53 → OnGrid ((i : ℝ) * 2 ^ (-5 : ℤ)) := fun i hi =>
    onGrid_of_int i _ hi (by norm_num)
  have hsr : val (qSh x) = Model.roundAt fmt (val x + val (fw wQ47)) := add_val hsf
  set j : ℤ := (n : ℤ) - 51 with hj
  have hjr : (((n : ℝ) - 51) / 32) = (j : ℝ) * 2 ^ (-5 : ℤ) := by rw [p7, hj]; push_cast; ring
  rw [hjr]
  have hd : |val x - (j : ℝ) * 2 ^ (-5 : ℤ)| ≤ 1 / 64 := by
    have g1 := round_nearest (grid (6755399441055744 + j + 1) (by rw [abs_lt]; omega))
      (val x + val (fw wQ47))
    have g2 := round_nearest (grid (6755399441055744 + j - 1) (by rw [abs_lt]; omega))
      (val x + val (fw wQ47))
    rw [← hsr, hsv, hMv] at g1 g2
    have := half_of_nearest (a := ((6755399441055744 + j : ℤ) : ℝ) * 2 ^ (-5 : ℤ) -
        (val x + 6755399441055744 * 2 ^ (-5 : ℤ))) (δ := 2 ^ (-5 : ℤ))
      (g1.trans (le_of_eq (by congr 1; push_cast; ring)))
      (g2.trans (le_of_eq (by congr 1; push_cast; ring))) (by positivity)
    rw [abs_sub_comm]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by rw [p7]; norm_num)))
    congr 1; push_cast; ring
  have hgj : OnGrid ((j : ℝ) * 2 ^ (-5 : ℤ)) := grid j (by rw [abs_lt]; omega)
  have e1 : val (qSh x) - val (fw wQ47) = (j : ℝ) * 2 ^ (-5 : ℤ) := by
    rw [hsv, hMv]; push_cast; ring
  obtain ⟨htf, htv⟩ := sub_ex hsf hMf (by rw [e1]; exact hgj) (by
    rw [e1, abs_mul, p7]
    have h1 : |(j : ℝ)| ≤ 128 := by
      rw [← Int.cast_abs]
      exact_mod_cast (show |j| ≤ 128 by rw [abs_le]; omega)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
    exact le_trans (by linarith only [h1]) (show (4 : ℝ) ≤ 2 ^ 64 by norm_num))
  rw [e1] at htv
  have hg : OnGrid (val x - val (qSh x - fw wQ47)) := by
    rw [htv]
    refine onGrid_sub_near (onGrid_val hxf) hgj ?_
    by_cases h0 : j = 0
    · left; rw [h0]; simp
    · right
      refine hd.trans ?_
      have : (1 : ℝ) ≤ |(j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      rw [abs_mul, p7, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
      linarith only [this]
  obtain ⟨hf, hv⟩ := sub_ex hxf htf hg (by
    rw [htv]; exact hd.trans (le_trans (by norm_num) (show (1 : ℝ) ≤ 2 ^ 64 by norm_num)))
  exact ⟨hxf, hd, hf, by unfold qZ; rw [hv, htv]⟩

/-! ## The cell and the divisor -/

/-- The cell of `y`. -/
def qI (j : BitVec 64) : BitVec 64 :=
  j + ((if j.toNat < 64 then 32#64 else 0#64) + (if j.toNat < 32 then 32#64 else 0#64))

/-- The index of the cell. -/
def qIx (j : BitVec 64) : ℕ := (qI j).toNat % 64

/-- The factors of the divisor. -/
def qD1 (j : BitVec 64) (x : Binary64) : Binary64 :=
  if j.toNat < 64 then x else fw 0x3ff0000000000000

def qD2 (j : BitVec 64) (x : Binary64) : Binary64 :=
  if j.toNat < 32 then x + fw 0x3ff0000000000000 else fw 0x3ff0000000000000

private theorem one_spec : Fin64 (fw 0x3ff0000000000000) ∧ val (fw 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold fw; rw [v]; norm_num⟩

/-- **The cell and the divisor**: `y = (i + 13)/32 + z` is `x`, `x + 1` or `x + 2`, and
`Γ(y) = Γ(x)·d₁·d₂`. -/
theorem qCellOf {x : Binary64} (h : (qJ x).toNat < 128) :
    Fin64 (qD1 (qJ x) x) ∧ Fin64 (qD2 (qJ x) x) ∧ |val (qD1 (qJ x) x)| ≤ 13 / 8 ∧
      |val (qD2 (qJ x) x)| ≤ 1 ∧
      (((qJ x).toNat < 64 ∧ val (qD1 (qJ x) x) = val x) ∨
        (64 ≤ (qJ x).toNat ∧ qD1 (qJ x) x = fw 0x3ff0000000000000)) ∧
      ((∀ n : ℕ, val x ≠ -(n : ℝ)) →
        val (qD1 (qJ x) x) ≠ 0 ∧ val (qD2 (qJ x) x) ≠ 0 ∧
        Real.Gamma (((qIx (qJ x) : ℝ) + 13) / 32 + val (qZ x)) =
          Real.Gamma (val x) * (val (qD1 (qJ x) x) * val (qD2 (qJ x) x))) := by
  obtain ⟨fx, hd, -, hz⟩ := qRed h
  obtain ⟨f1, v1⟩ := one_spec
  rw [hz]
  set j := qJ x
  set n := j.toNat with hn
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the index
  have hI : qIx j = if n < 32 then n else if n < 64 then n - 32 else n - 64 := by
    unfold qIx qI
    rw [← hn, BitVec.toNat_add, BitVec.toNat_add, ← hn]
    split_ifs <;> simp <;> omega
  by_cases h32 : n < 32
  · have h64 : n < 64 := by omega
    have n1 : (n : ℝ) ≤ 31 := by exact_mod_cast (by omega : n ≤ 31)
    have g : OnGrid (val x + 1) := by
      have g1 : OnGrid (1 : ℝ) := by
        have := onGrid_int 1 (by norm_num); push_cast at this; exact this
      have e : val x + 1 = -(-val x - 1) := by ring
      rw [e, ← sterbenz (onGrid_neg (onGrid_val fx)) g1 (by linarith only [d1, d2, n0, n1])
        (by linarith only [d1, d2, n0, n1])]
      exact onGrid_neg (onGrid_roundAt _)
    have fa : Fin64 (x + fw 0x3ff0000000000000) := add_fin fx f1 (by
      rw [v1]
      refine le_trans ?_ (show (2 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num)
      rw [abs_le]; constructor <;> linarith only [d1, d2, n0, n1])
    have va : val (x + fw 0x3ff0000000000000) = val x + 1 := by
      rw [add_val fa, v1, roundAt_of_onGrid g]
    rw [hI, ite_eq_left h32]
    unfold qD1 qD2
    rw [← hn, ite_eq_left h64, ite_eq_left h32, va]
    refine ⟨fx, fa, ?_, ?_, Or.inl ⟨h64, rfl⟩, fun hp => ?_⟩
    · rw [abs_le]; constructor <;> linarith only [d1, d2, n0, n1]
    · rw [abs_le]; constructor <;> linarith only [d1, d2, n0, n1]
    · have h0 : val x ≠ 0 := by simpa using hp 0
      have h1 : val x + 1 ≠ 0 := fun e => hp 1 (by push_cast; linarith only [e])
      refine ⟨h0, h1, ?_⟩
      rw [show ((n : ℝ) + 13) / 32 + (val x - ((n : ℝ) - 51) / 32) = val x + 1 + 1 by ring,
        Real.Gamma_add_one h1, Real.Gamma_add_one h0]
      ring
  by_cases h64 : n < 64
  · have n1 : (n : ℝ) ≤ 63 := by exact_mod_cast (by omega : n ≤ 63)
    have n2 : (32 : ℝ) ≤ n := by exact_mod_cast (by omega : 32 ≤ n)
    rw [hI, ite_eq_right h32, ite_eq_left h64, Nat.cast_sub (by omega)]
    unfold qD1 qD2
    rw [← hn, ite_eq_left h64, ite_eq_right h32, v1]
    refine ⟨fx, f1, ?_, by norm_num, Or.inl ⟨h64, rfl⟩, fun hp => ?_⟩
    · rw [abs_le]; constructor <;> linarith only [d1, d2, n1, n2]
    · have h0 : val x ≠ 0 := by simpa using hp 0
      refine ⟨h0, one_ne_zero, ?_⟩
      rw [show ((n : ℝ) - ((32 : ℕ) : ℝ) + 13) / 32 + (val x - ((n : ℝ) - 51) / 32) = val x + 1 by
        push_cast; ring, Real.Gamma_add_one h0]
      ring
  · rw [hI, ite_eq_right h32, ite_eq_right h64, Nat.cast_sub (by omega)]
    unfold qD1 qD2
    rw [← hn, ite_eq_right h64, ite_eq_right h32, v1]
    refine ⟨f1, f1, by norm_num, by norm_num, Or.inr ⟨by omega, rfl⟩, fun _ =>
      ⟨one_ne_zero, one_ne_zero, ?_⟩⟩
    rw [show ((n : ℝ) - ((64 : ℕ) : ℝ) + 13) / 32 + (val x - ((n : ℝ) - 51) / 32) = val x by
      push_cast; ring]
    ring

/-- `d₂ = 0` at `x = -1`. -/
theorem qD2_neg_one {j : BitVec 64} {x : Binary64} (hj : j.toNat < 32) (fx : Fin64 x)
    (hx : val x = -1) : val (qD2 j x) = 0 := by
  obtain ⟨f1, v1⟩ := one_spec
  unfold qD2
  rw [ite_eq_left hj]
  obtain ⟨-, v⟩ := add_ex fx f1 (by rw [hx, v1]; norm_num; exact onGrid_zero)
    (by rw [hx, v1]; norm_num)
  rw [v, hx, v1]; norm_num

end Mathri.Lgamma
