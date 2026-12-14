/-
The pair kernel of the correctly rounded fast path without FMA (`c64FKPN true`): the exact
products by Dekker's product, the other `fma`s as a product and a sum (`Mathri.Sin.c64FKN_spec`).
On the Payne–Hanek reduction without FMA (`nfPH_spec`, within `2^-69·|r| + 2^-126`), `h + l` is
within `51·2^-69·|sin X|` of `sin X` (`nfFKP_ok`), against `37·2^-69` with FMA: at `|sin X| = 2^-61`
the absolute errors dominate, the kernel's `2^-125` and the reduction's `2^-126`.
-/
module

public import Mathri.Sin.F64.CR.Fast

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000 in
/-- **The fast path's error without FMA, relative**: as `c64_fast_rel`, on a reduction within
`2^-69·|r| + 2^-126`. -/
theorem c64_fast_relN {k : ℤ} {X r sh sl ch cl rh rl h l : ℝ}
    (hk : |h + l - ((sh + sl) * Real.cos (rh + rl) + (ch + cl) * Real.sin (rh + rl))| ≤
      1 / 2 ^ 74 * (|sh| + |rh|) + 1 / 2 ^ 125)
    (hl : |l| ≤ 1 / 2 ^ 25 * (|sh| + |rh|) + 1 / 2 ^ 74)
    (htS : |sh + sl - Real.sin (k * Real.pi / 128)| ≤ 1 / 2 ^ 100 * |Real.sin (k * Real.pi / 128)|)
    (htC : |ch + cl - Real.cos (k * Real.pi / 128)| ≤ 1 / 2 ^ 100)
    (hSL : |sl| ≤ 1 / 2 ^ 52 * |sh|) (hrl : |rl| ≤ 1 / 2 ^ 51 * |rh| + 1 / 2 ^ 76)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |rh + rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |h + l - Real.sin X| ≤ 51 / 2 ^ 69 * |Real.sin X| ∧ |l| ≤ 1 / 2 ^ 12 * |Real.sin X| := by
  set a := k * Real.pi / 128 with ha
  have hge : 3 / 5 * |r| ≤ |Real.sin (a + r)| := d1_sin_ge k hr
  rw [hX] at hlow ⊢
  set s := Real.sin (a + r) with hs
  set ρ := rh + rl with hρ
  have hs0 : 0 ≤ |s| := abs_nonneg s
  -- `|sin a| ≤ 3·|s|`
  have hS : |Real.sin a| ≤ 3 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith
  -- `|sh|`, `|ρ|`, `|rh|`
  have hsh : |sh| ≤ (1 + 1 / 2 ^ 51) * |Real.sin a| := by
    have h1 := abs_sub_abs_le_abs_sub (sh + sl) (Real.sin a)
    have h2 := abs_sub_abs_le_abs_sub sh (-sl)
    rw [sub_neg_eq_add, abs_neg] at h2
    have := abs_nonneg (Real.sin a)
    nlinarith
  have hρr : |ρ| ≤ (1 + 1 / 2 ^ 69) * |r| + 1 / 2 ^ 126 := by
    have := abs_sub_abs_le_abs_sub ρ r; linarith
  have hrh : |rh| ≤ (1 + 1 / 2 ^ 50) * |ρ| + 1 / 2 ^ 75 := by
    have h2 := abs_sub_abs_le_abs_sub rh (-rl)
    rw [sub_neg_eq_add, abs_neg] at h2
    have := abs_nonneg ρ
    nlinarith
  -- the table and the reduction
  have ht : |(sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)| ≤
      1 / 2 ^ 100 * |Real.sin a| + 1 / 2 ^ 100 * |ρ| := by
    rw [Real.sin_add a ρ, show (sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ -
      (Real.sin a * Real.cos ρ + Real.cos a * Real.sin ρ) =
        (sh + sl - Real.sin a) * Real.cos ρ + (ch + cl - Real.cos a) * Real.sin ρ by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 := Real.abs_cos_le_one ρ
    have c2 := Real.abs_sin_le_abs (x := ρ)
    have := mul_le_mul htS c1 (abs_nonneg _) (by positivity)
    have := mul_le_mul htC c2 (abs_nonneg _) (by norm_num)
    linarith
  have hsr : |Real.sin (a + ρ) - s| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + ρ - (a + r) = ρ - r by ring]; exact hred
  have e : h + l - s = (h + l - ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ)) +
      ((sh + sl) * Real.cos ρ + (ch + cl) * Real.sin ρ - Real.sin (a + ρ)) +
        (Real.sin (a + ρ) - s) := by ring
  constructor
  · rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith
  · linarith


/-- **A pair kernel's promise without FMA, as precise as the correctly rounded fast path asks**:
on the reduction `nfPH_spec` gives, `h + l` within `51·2^-69·|sin X|` of `sin X`, and
`|l| ≤ 2^-12·|sin X|`. -/
def C64NfKerPOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 69 * |r| + 1 / 2 ^ 126 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl).1 ∧ Fin64 (ker i rh rl).2 ∧
      |val (ker i rh rl).1 + val (ker i rh rl).2 - Real.sin X| ≤ 51 / 2 ^ 69 * |Real.sin X| ∧
      |val (ker i rh rl).2| ≤ 1 / 2 ^ 12 * |Real.sin X|

set_option maxRecDepth 20000 in
/-- **The kernel without FMA is within `51·2^-69` relative before its test.** -/
theorem nfFKP_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) :
    C64NfKerPOK (c64FKPN true T.ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨sh, sl, ch, cl, fh, fl, hk, hlk, tS, tC, hSL⟩ :=
    c64FKPN_pre true hok hcr hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨hrel, hlr⟩ := c64_fast_relN (k := K) hk hlk tS tC hSL hl hX hr hred hlow
  exact ⟨fh, fl, hrel, hlr⟩

end Mathri.NoFma
