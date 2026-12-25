/-
Proofs of the ends of the fast paths that the binary64 `b^x - 1` share (`Mathri.Expm1.F64.M1Fn`), for
a kernel within `ε·t` of `b^x` whose `t - 1` is exact (`M1OK`):

* `m1CREnd_spec`: the rounding test, for `D ≥ ε + 2^-64`;
* `expm1_ge`: a lower bound on `|e^z - 1|`;
* `m1Shell`, `m1Shell_out`: the inputs of a fast path, `lo ≤ |x| < hi`, and `slow` on the others.
-/
module

public import Mathri.Expm1.F64.M1Fn
public import Mathri.F64.Ops
public import Mathri.F64.Scale
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the kernel promises for `Y = b^x - 1`: `t + t·q` within `ε·t` of `b^x`, `t - 1` exact. -/
structure M1OK (t q : Binary64) (Y ε : ℝ) : Prop where
  ft : Fin64 t
  fq : Fin64 q
  t1 : 1 / 2 ^ 13 ≤ val t
  t2 : val t ≤ 2 ^ 12
  grid : OnGrid (val t - 1)
  hq : |val q| ≤ 679 / 10 ^ 6
  hV : |val t * val q + val t - (Y + 1)| ≤ ε * val t

private theorem one_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- `A = t - 1`. -/
theorem m1SubOne {t : Binary64} (ft : Fin64 t) (t0 : 0 < val t) (t2 : val t ≤ 2 ^ 12)
    (hg : OnGrid (val t - 1)) :
    Fin64 (t - d64 wOne64) ∧ val (t - d64 wOne64) = val t - 1 ∧ |val (t - d64 wOne64)| ≤ 2 ^ 13 := by
  obtain ⟨f1, v1⟩ := one_spec
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos t0]; exact t2
  have fA := (rn_sub ft f1 hta (by rw [v1, abs_one]) (by norm_num)).1
  have vA : val (t - d64 wOne64) = val t - 1 := by rw [sub_exact fA (by rw [v1]; exact hg), v1]
  refine ⟨fA, vA, ?_⟩
  rw [vA, abs_le]; constructor <;> norm_num at t2 ⊢ <;> linarith only [t0, t2]

/-- **The rounding test.** -/
theorem m1CREnd_spec {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + 1 / 2 ^ 64 + 1 / 2 ^ 90 ≤ d) (hd2 : |d| ≤ 1 / 2 ^ 60) {t q z : Binary64} {Y : ℝ}
    (h : M1OK t q Y ε) (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (m1CREnd D t q z) ∧ val (m1CREnd D t q z) = Model.roundAt fmt Y := by
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  obtain ⟨fD, vD⟩ := of_decodes hD
  have hd' : (ε : ℝ) + 1 / 2 ^ 64 + 1 / 2 ^ 90 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have hDa : |val (d64 D)| ≤ 1 / 2 ^ 60 := by
    rw [show val (d64 D) = d from vD]
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact t2
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  unfold m1CREnd
  dsimp only
  set A := t - d64 wOne64
  obtain ⟨fm, -, am⟩ := rn_sub fq fD hq hDa (by norm_num)
  obtain ⟨fp, -, ap⟩ := rn_add fq fD hq hDa (by norm_num)
  have em := rnd_lt (v := val q - val (d64 D)) 10 (by norm_num)
    ((abs_sub _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  have ep := rnd_lt (v := val q + val (d64 D)) 10 (by norm_num)
    ((abs_add_le _ _).trans ((add_le_add hq hDa).trans (by norm_num)))
  rw [← sub_val fm, show val (d64 D) = d from vD] at em
  rw [← add_val fp, show val (d64 D) = d from vD] at ep
  obtain ⟨gy, -, -⟩ := rn_fma ft fq fA hta hq hAa (by norm_num)
  obtain ⟨ga, -, -⟩ := rn_fma ft fm fA hta am hAa (by norm_num)
  obtain ⟨gb, -, -⟩ := rn_fma ft fp fA hta ap hAa (by norm_num)
  split_ifs with h
  · refine ⟨gy, ?_⟩
    rw [fma_val gy]
    have hm2 := (abs_le.1 em).2
    have hp1 := (abs_le.1 ep).1
    have hr : (1 : ℝ) / 2 ^ (10 + 54) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 64 + 1 / 2 ^ 90 := by norm_num
    have hε : 0 ≤ (ε : ℝ) := by
      by_contra hc
      have := mul_neg_of_neg_of_pos (not_le.1 hc) ht0
      linarith only [(abs_nonneg _).trans hV, this]
    have m1 : val (q - d64 D) ≤ val q - ε := by linarith only [hm2, hd', hr]
    have m2 : val q + ε ≤ val (q + d64 D) := by linarith only [hp1, hd', hr]
    have k1 := mul_le_mul_of_nonneg_left m1 ht0.le
    have k2 := mul_le_mul_of_nonneg_left m2 ht0.le
    have k3 := mul_nonneg hε ht0.le
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    exact quickSqueeze gb (fun _ => fma_val ga) (fma_val gb) h
      (by linarith only [k1, k3]) (by linarith only [k2, k3])
      (by rw [vA]; linarith only [k1, V2]) (by rw [vA]; linarith only [k2, V1])
  · exact hz

/-- `|e^z - 1| ≥ z0 - z0²` from `|z| ≥ z0` on. -/
theorem expm1_ge {z z0 : ℝ} (h0 : 0 ≤ z0) (h1 : z0 ≤ 1) (hz : z0 ≤ |z|) :
    z0 - z0 ^ 2 ≤ |Real.exp z - 1| := by
  rcases le_abs.1 hz with h | h
  · have := Real.add_one_le_exp z
    refine le_trans ?_ (le_abs_self _)
    linarith only [this, h, sq_nonneg z0]
  · have h2 : Real.exp z ≤ Real.exp (-z0) := Real.exp_le_exp.2 (by linarith only [h])
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -z0)
      (by rw [abs_neg, abs_of_nonneg h0]; exact h1))).2
    rw [neg_sq] at h3
    refine le_trans ?_ (neg_le_abs _)
    linarith only [h2, h3]

/-! ## The whole programs -/

/-- The word of `|x|` in `[lo, hi)`: what the shell needs of its two words. -/
structure M1Rng (lo hi : BitVec 64) (Lo Hi : ℝ) : Prop where
  h1 : 2 ^ 52 ≤ lo.toNat
  h2 : lo.toNat ≤ hi.toNat
  h3 : hi.toNat < 2047 * 2 ^ 52
  hLo : wordAbs lo.toNat = Lo
  hHi : wordAbs hi.toNat = Hi

/-- The shell with a result of any type: `fast` on `Lo ≤ |x| < Hi`, or `slow`. -/
theorem m1Shell {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (R : M1Rng lo hi Lo Hi)
    (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ Lo ≤ |val x| ∧ |val x| < Hi ∧ quickShellF lo hi fast slow x = fast x ∨
      quickShellF lo hi fast slow x = slow x := by
  obtain ⟨h1, h2, h3, hLo, hHi⟩ := R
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

theorem m1Shell_out {α : Type} {lo hi : BitVec 64} {Lo Hi : ℝ} (R : M1Rng lo hi Lo Hi)
    (fast slow : Binary64 → α) {x : Binary64} (hx : Fin64 x → |val x| < Lo ∨ Hi ≤ |val x|) :
    quickShellF lo hi fast slow x = slow x :=
  (m1Shell R fast slow x).resolve_left fun h =>
    (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))

end Mathri.Expm1
