/-
What the first stages of the correctly rounded binary64 `expm1`, `sinh` and `cosh` share. Their table
has 42-bit values `t` (`Mathri.Exp2.quickTH_spec`), so that `t - 1` or the sum of two entries is
exact, and a tail `lam`, `|lam| ≤ 2^-42`, that enters as `lam·(1 + r)`:

* `quickHQ_real`: `q = r²·p + (r + lam·(1 + r))` with its roundings is within `3.425·2^-63` of
  `E + lam·(1 + E)`, `E = e^z - 1`: `2.94` as in `exp`, and `0.48` for the dropped `lam·r²/2`;
* `quickHV_err`: `t + t·q` is then within `3.43·2^-63·t` of `t·(1 + lam)·e^z`;
* `quickSqueeze`: the rounding test on two bounds;
* `quickShell_ge`: the inputs of a first stage, with their lower end.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The value of `wQC3`. -/
noncomputable def rC3 : ℝ := 750599952838479 / 4503599627370496
/-- The value of `wQC4`. -/
noncomputable def rC4 : ℝ := 6004799503160661 / 144115188075855872

theorem quickHQ_real {ρ z lam w p l s q : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8)
    (hrz : |ρ - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (ew : |w - ρ * ρ| ≤ 1 / 2 ^ 74 + 1 / 2 ^ 200)
    (ep : |p - (1 / 2 + z * (rC3 + z * rC4))| ≤ 3 / 2 ^ 54) (hp : |p| ≤ 503 / 1000)
    (el : |l - lam * (1 + ρ)| ≤ 1 / 2 ^ 90) (es : |s - (ρ + l)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200)
    (eq : |q - (w * p + s)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200) :
    |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63 := by
  have hE := quickE_poly hz
  change |z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - (Real.exp z - 1)| ≤ _ at hE
  set E := Real.exp z - 1
  have hzz : |z * z| ≤ 67691 / 10 ^ 8 * (67691 / 10 ^ 8) := pm hz hz
  have hρz : |ρ + z| ≤ 1355 / 10 ^ 6 := by
    have := abs_add_le (ρ - z) (2 * z)
    rw [show ρ - z + 2 * z = ρ + z by ring, abs_mul, abs_two] at this
    linarith only [this, hrz, hz]
  -- the cubic part at `z`
  have hc : |rC3 + z * rC4| ≤ 1 / 5 := by
    have c3 : |rC3| ≤ 17 / 100 := by unfold rC3; norm_num [abs_le]
    have c4 : |rC4| ≤ 5 / 100 := by unfold rC4; norm_num [abs_le]
    refine (abs_add_le _ _).trans ?_
    linarith only [c3, pm hz c4]
  have hP : |1 / 2 + z * (rC3 + z * rC4)| ≤ 5002 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [pm hz hc]
  -- `E - z ≈ z²/2`
  have hEz : |E - z| ≤ 2293 / 10 ^ 10 := by
    have m := pm hzz hP
    have e : E - z = z * z * (1 / 2 + z * (rC3 + z * rC4)) -
        (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - E) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [m, hE]
  have hEρ : |ρ - E| ≤ 22931 / 10 ^ 11 := by
    rw [show ρ - E = (ρ - z) - (E - z) by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [hrz, hEz]
  have m1 := pm hlam hEρ
  have m2 := pm ew hp
  have m3 := pm (pm hrz hρz) hp
  have m4 := pm hzz ep
  have e : q - (E + lam * (1 + E)) =
      ((q - (w * p + s)) + (s - (ρ + l)) + (l - lam * (1 + ρ)) + (ρ - z)) +
      ((w - ρ * ρ) * p + (ρ - z) * (ρ + z) * p +
        z * z * (p - (1 / 2 + z * (rC3 + z * rC4))) + lam * (ρ - E)) +
      (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - E) := by ring
  rw [e]
  have a1 := abs_add_le (((q - (w * p + s)) + (s - (ρ + l)) + (l - lam * (1 + ρ)) + (ρ - z)) +
      ((w - ρ * ρ) * p + (ρ - z) * (ρ + z) * p +
        z * z * (p - (1 / 2 + z * (rC3 + z * rC4))) + lam * (ρ - E)))
      (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - E)
  have a2 := abs_add_le ((q - (w * p + s)) + (s - (ρ + l)) + (l - lam * (1 + ρ)) + (ρ - z))
      ((w - ρ * ρ) * p + (ρ - z) * (ρ + z) * p +
        z * z * (p - (1 / 2 + z * (rC3 + z * rC4))) + lam * (ρ - E))
  have a3 := abs_add4 (q - (w * p + s)) (s - (ρ + l)) (l - lam * (1 + ρ)) (ρ - z)
  have a4 := abs_add4 ((w - ρ * ρ) * p) ((ρ - z) * (ρ + z) * p)
      (z * z * (p - (1 / 2 + z * (rC3 + z * rC4)))) (lam * (ρ - E))
  linarith only [a1, a2, a3, a4, eq, es, el, hrz, m1, m2, m3, m4, hE]

/-- `t + t·q` against `t·(1 + lam)·e^z`, for a table entry `h·(1 + lam) ≈ A`. -/
theorem quickHV_err {s h lam q z A : ℝ} (hs : 0 < s) (h1 : 1 ≤ h) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hq : |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ 3425 / 1000 / 2 ^ 63) :
    |q| ≤ 679 / 10 ^ 6 ∧
      |s * h * q + s * h - s * A * Real.exp z| ≤ 343 / 100 / 2 ^ 63 * (s * h) := by
  have hh : 0 < h := by linarith only [h1]
  have hE := quickEE hz
  set E := Real.exp z - 1 with hEd
  have hE1 : |1 + E| ≤ 1001 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have hEt : |E + lam * (1 + E)| ≤ 678 / 1000000 + 1 / 2 ^ 42 * (1001 / 1000) :=
    (abs_add_le _ _).trans (add_le_add hE (pm hlam hE1))
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hEt], ?_⟩
  have hT' : |h * (1 + lam) - A| ≤ 2 / 2 ^ 74 * h := by
    have := (abs_le.1 hlam).2
    nlinarith only [hT, this, hh]
  have m1 := pm hT' hE1
  have m2 := pm (abs_of_pos hh).le hq
  have e : s * h * q + s * h - s * A * Real.exp z =
      s * ((h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))) := by rw [hEd]; ring
  rw [e, abs_mul, abs_of_pos hs]
  have a1 := abs_add_le ((h * (1 + lam) - A) * (1 + E)) (h * (q - (E + lam * (1 + E))))
  have hsum : |(h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))| ≤
      343 / 100 / 2 ^ 63 * h := by linarith only [a1, m1, m2, hh]
  have := mul_le_mul_of_nonneg_left hsum hs.le
  linarith only [this]

/-- **The rounding test on two bounds**: when `α ≤ β` enclose `V` and `Y`, and round to the same
binary64, `RN(V) = RN(Y)`. -/
theorem quickSqueeze {a b : Binary64} {α β V Y : ℝ} (fb : Fin64 b)
    (va : Fin64 a → val a = Model.roundAt fmt α) (vb : val b = Model.roundAt fmt β)
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b))
    (hV1 : α ≤ V) (hV2 : V ≤ β) (hY1 : α ≤ Y) (hY2 : Y ≤ β) :
    Model.roundAt fmt V = Model.roundAt fmt Y := by
  obtain ⟨fa, hab⟩ := val_of_word_eq fb h
  have e : Model.roundAt fmt α = Model.roundAt fmt β := by rw [← va fa, ← vb, hab]
  have a1 := Model.roundAt_mono fmt hV1
  have a2 := Model.roundAt_mono fmt hV2
  have b1 := Model.roundAt_mono fmt hY1
  have b2 := Model.roundAt_mono fmt hY2
  linarith only [e, a1, a2, b1, b2]

/-- The inputs of a first stage, `Lo ≤ |x| < Hi`; `slow` on the others. -/
theorem quickShell_ge {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat)
    (h2 : lo.toNat ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52) (hLo : wordAbs lo.toNat = Lo)
    (hHi : wordAbs hi.toNat = Hi) (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ Lo ≤ |val x| ∧ |val x| < Hi ∧ quickShellF lo hi fast slow x = fast x ∨
      quickShellF lo hi fast slow x = slow x := by
  unfold quickShellF
  split_ifs with h
  · refine .inl ?_
    rw [BitVec.toNat_sub, BitVec.toNat_sub, word64_abs_toNat] at h
    have ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
    have hax : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat ∧
        ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat := by omega
    have hw := toNatBits_lt64 x
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have b1 := (word_cmp hf (h1.trans h2)).1 hax.1
    have b2 := word_ge hf h1 hax.2
    rw [hHi] at b1; rw [hLo] at b2
    exact ⟨hf, b2, b1, rfl⟩
  · exact .inr rfl

/-- `slow` outside a first stage's range. -/
theorem quickShell_out {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (h1 : 2 ^ 52 ≤ lo.toNat)
    (h2 : lo.toNat ≤ hi.toNat) (h3 : hi.toNat < 2047 * 2 ^ 52) (hLo : wordAbs lo.toNat = Lo)
    (hHi : wordAbs hi.toNat = Hi) (fast slow : Binary64 → α) {x : Binary64}
    (hx : Fin64 x → |val x| < Lo ∨ Hi ≤ |val x|) : quickShellF lo hi fast slow x = slow x :=
  (quickShell_ge h1 h2 h3 hLo hHi fast slow x).resolve_left fun h =>
    (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))

/-- The integer of the reduction, from the bound on `x`. -/
theorem quickN {X B : ℝ} {n N : ℤ} (hX : |X| ≤ B) (hz : |X - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8)
    (hN : B + 67691 / 10 ^ 8 < (N + 1) * (693147 / 10 ^ 6 / 512)) : |n| ≤ N := by
  have hL : 693147 / 10 ^ 6 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have h1 : |(n : ℝ) * (Real.log 2 / 512)| ≤ B + 67691 / 10 ^ 8 := by
    have := abs_sub_abs_le_abs_sub (n * (Real.log 2 / 512)) X
    rw [abs_sub_comm] at this
    linarith only [this, hX, hz]
  rw [abs_mul, abs_of_pos (by linarith only [hL] : 0 < Real.log 2 / 512)] at h1
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [hL] :
    693147 / 10 ^ 6 / 512 ≤ Real.log 2 / 512) (abs_nonneg (n : ℝ))
  have h3 : |(n : ℝ)| < N + 1 := by
    have h4 : |(n : ℝ)| * (693147 / 10 ^ 6 / 512) < (N + 1) * (693147 / 10 ^ 6 / 512) := by
      linarith only [h1, h2, hN]
    exact lt_of_mul_lt_mul_right h4 (by norm_num)
  rw [← Int.cast_abs] at h3
  have : |n| < N + 1 := by exact_mod_cast h3
  omega

/-- The values of the reduction's exponential: `e^x = 2^k·2^(j/512)·e^z`. -/
theorem quickExp {X z : ℝ} {n k : ℤ} {j : ℕ} (hz : z = X - n * (Real.log 2 / 512))
    (hn : n = 512 * k + j) :
    Real.exp X = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp z := by
  have hxe : X = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + z := by
    have : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
    rw [hz, this]; ring
  rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
    Mathri.Real.two_rpow_int]

end Mathri.Exp
