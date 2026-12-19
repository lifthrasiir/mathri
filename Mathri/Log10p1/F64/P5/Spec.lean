/-
The binary64 `log10p1_p5` (`Mathri.Log10p1.F64.P5.Fn`) against the promise of `log10p1`
(`Log10p1Spec64`), with no axiom: within `2^5` ulp of `log10(1 + x)` around a kernel within `2^3`
ulp of `log` (`l10p1m64F_spec`).

Where the test holds (`2^-20 ≤ |x| < 2^1022`, `x > -1`), `X + T = 1 + x` exactly with
`|T| ≤ 2^-52·X` (`Mathri.Log1p.log1pT_spec`), so `Y = log(1 + x) = log X + log(1 + t)`, `t = T/X`.
With `|Y| ≥ 2^-21`:

* the kernel `k` is within `8·ulp(log X) ≤ 2^-49·|log X|` of `log X`, and `|log X| ≤ |Y| + 2^-51`;
* `c = RN(t)` is within `2^-105 + 2^-103` of `log(1 + t)`;
* `s = RN(k + c)` adds `2^-53·|k + c|`, so `|s - Y| ≤ 1.13·2^-49·|Y|`;
* `RN(s·C)`, `|C - 1/ln 10| ≤ 2^-56`, is within `1.2·2^-49·|Z| ≤ 2^-48·|Z| ≤ 2^5·ulp(Z)` of
  `Z = log10(1 + x) = Y/ln 10`.

Elsewhere the faithful `slow` (`log10p1_p0`) owns every special input.
-/
module

public import Mathri.Log10p1.F64.P5.Fn
public import Mathri.Log10p1.Spec
import Mathri.Log10p1.F64.PnSpec
import Mathri.Log10p1.Real
import Mathri.Log1p.F64.PnSpec
import Mathri.Log1p.F64.P0.Red
import Mathri.Log1p.Real
import Mathri.Real.Log2
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Ovf
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Log1p

set_option exponentiation.threshold 2000

/-- `ulp v ≤ 2^-52·|v|` from `2^-1021` up. -/
private theorem ulp_le_rel {v : ℝ} (hv : 1 / 2 ^ 1021 ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
  have hp : 0 < |v| := lt_of_lt_of_le (by norm_num) hv
  have hv0 : v ≠ 0 := abs_pos.1 hp
  set e := Int.log 2 |v|
  have h1 : |v| < (2 : ℝ) ^ (e + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) |v|
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ e ≤ |v| := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hp
    exact_mod_cast this
  have he : -1021 ≤ e := by
    have : ((2 : ℕ) : ℝ) ^ (-1021 : ℤ) ≤ |v| := by
      rw [show ((2 : ℕ) : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]; exact hv
    exact (Int.zpow_le_iff_le_log (by norm_num) hp).1 this
  have hu := ulp_le_of_lt hv0 (by omega) h1
  rw [show e + 1 - 53 = e - 52 by ring, zpow_sub₀ (by norm_num)] at hu
  calc ulp v ≤ 2 ^ e / 2 ^ (52 : ℤ) := hu
    _ ≤ |v| / 2 ^ 52 := by
      rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
      exact div_le_div_of_nonneg_right h2 (by norm_num)

/-- `|log v| ≤ 1024` on `[2^-53, 2^1024]`. -/
private theorem abs_log_le {v : ℝ} (h1 : 1 / 2 ^ 53 ≤ v) (h2 : v ≤ 2 ^ 1024) : |Real.log v| ≤ 1024 := by
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) h1
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  have a := Real.log_le_log hv h2
  have b := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at a
  rw [one_div, Real.log_inv, Real.log_pow] at b
  push_cast at a b
  rw [abs_le]; constructor <;> nlinarith only [a, b, l2, l2']

/-- `|log(1 + t) - t| ≤ 2^-103` and `|log(1 + t)| ≤ 2^-51` for `|t| ≤ 2^-52`. -/
private theorem log1p_tiny {t : ℝ} (ht : |t| ≤ 1 / 2 ^ 52) :
    |Real.log (1 + t) - t| ≤ 1 / 2 ^ 103 ∧ |Real.log (1 + t)| ≤ 1 / 2 ^ 51 := by
  have h := Mathri.Real.log_one_add_taylor (w := t) (by linarith only [ht]) 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  have ht0 := abs_nonneg t
  have h2 : |t| ^ 2 ≤ 1 / 2 ^ 104 := by
    have := pow_le_pow_left₀ ht0 ht 2; norm_num at this ⊢; linarith only [this]
  have h3 : |t| ^ 2 / (1 - |t|) ≤ 1 / 2 ^ 103 := by
    rw [div_le_iff₀ (by linarith only [ht])]
    nlinarith only [h2, ht, ht0]
  refine ⟨h.trans h3, ?_⟩
  have := abs_sub_abs_le_abs_sub (Real.log (1 + t)) t
  linarith only [this, h, h3, ht]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **The fast path**: `RN(RN(K(X) + RN(T/X))·C)` within `2^5` ulp of `log10(1 + x)` where the
test holds, for a `K` within `2^3` ulp of `log` on positive normal inputs. -/
theorem l10p1m64_fast {K : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (3 : ℤ) * ulp (Real.log (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 ((K (log1pT x).1 + (log1pT x).2 / (log1pT x).1) * d64 wInvLn10D) ∧
      |val ((K (log1pT x).1 + (log1pT x).2 / (log1pT x).1) * d64 wInvLn10D) - l10p1 (val x)| ≤
        2 ^ (5 : ℤ) * ulp (l10p1 (val x)) := by
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := log1pT_spec hx h1 hn
  set X := (log1pT x).1
  set T := (log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  -- `t = T/X`
  have htb : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (htb.trans (by norm_num))
  have ec := rn_err (val T / val X)
  rw [← vc] at ec
  obtain ⟨hl1t, hl2t⟩ := log1p_tiny htb
  -- `log(1 + x) = log X + log(1 + t)`
  set Y := Real.log (1 + val x) with hYd
  set LX := Real.log (val X)
  have hsplit : Y = LX + Real.log (1 + val T / val X) := by
    rw [hYd, ← hsum, show val X + val T = val X * (1 + val T / val X) by field_simp]
    have : 0 < 1 + val T / val X := by have := (abs_le.1 htb).1; linarith only [this]
    exact Real.log_mul hXp.ne' this.ne'
  have hY : 1 / 2 ^ 20 / 2 ≤ |Y| :=
    log1p_abs_ge (by linarith only [h1]) (by norm_num) hlo (by norm_num)
  have hLX1 : |LX| ≤ |Y| + 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub LX Y
    rw [hsplit] at this ⊢
    have e : LX - (LX + Real.log (1 + val T / val X)) = -Real.log (1 + val T / val X) := by ring
    rw [e, abs_neg] at this
    linarith only [this, hl2t]
  have hLX2 : |Y| - 1 / 2 ^ 51 ≤ |LX| := by
    have := abs_sub_abs_le_abs_sub Y LX
    rw [hsplit] at this ⊢
    have e : LX + Real.log (1 + val T / val X) - LX = Real.log (1 + val T / val X) := by ring
    rw [e] at this
    linarith only [this, hl2t]
  have hXmax : val X ≤ 2 ^ 1024 := by
    have := abs_val_le_max fX
    rw [posMax_eq] at this
    have := (abs_le.1 this).2
    linarith only [this, show (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) ≤ 2 ^ 1024 by norm_num]
  have hLXb := abs_log_le hX0 hXmax
  -- the kernel
  have hXlo : 2 ^ (-1022 : ℤ) ≤ val X := by
    have : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [this]; linarith only [hX0]
  obtain ⟨fk, ek⟩ := hK X fX hXlo
  have hu := ulp_le_rel (v := LX) (by linarith only [hLX2, hY])
  have ek' : |val (K X) - LX| ≤ 8 * (|LX| / 2 ^ 52) := by
    have := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2 ^ (3 : ℤ))
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at this ek
    linarith only [ek, this]
  -- `s = RN(k + c)`
  have hkc : |val (K X) + val (T / X)| ≤ 2 ^ 64 := by
    have a1 := abs_sub_abs_le_abs_sub (val (K X)) LX
    have a2 := abs_add_le (val (K X)) (val (T / X))
    have a3 := abs_sub_abs_le_abs_sub (val (T / X)) (val T / val X)
    rw [abs_le] at hLXb
    have a4 : |LX| ≤ 1024 := abs_le.2 hLXb
    linarith only [a1, a2, a3, a4, ek', ec, htb, abs_nonneg (val T / val X)]
  obtain ⟨fs, vs⟩ := add_ok fk fc hkc
  have es := rn_err (val (K X) + val (T / X))
  rw [← vs] at es
  -- the product
  obtain ⟨fC, vC⟩ := F64.of_decodes wInvLn10D_dec
  obtain ⟨hcl0, hl1⟩ := wInvLn10D_err
  set c : ℝ := ((7823553867474190 / 18014398509481984 : ℚ) : ℝ) with hcd
  have hcp : (0 : ℝ) < c := by rw [hcd]; norm_num
  have hcl : c ≤ 4343 / 10000 := by rw [hcd]; norm_num
  set s := K X + T / X
  have hsY : |val s - Y| ≤ 113 / 100 / 2 ^ 49 * |Y| := by
    have t1 : val s - Y = (val s - (val (K X) + val (T / X))) + (val (K X) - LX) +
        (val (T / X) - val T / val X) + (val T / val X - Real.log (1 + val T / val X)) := by
      rw [hsplit]; ring
    have t2 : |val (K X) + val (T / X)| ≤ 2 * |Y| := by
      have a1 := abs_add_le (val (K X)) (val (T / X))
      have a2 := abs_sub_abs_le_abs_sub (val (K X)) LX
      have a3 := abs_sub_abs_le_abs_sub (val (T / X)) (val T / val X)
      have a4 : |val T / val X| ≤ 1 / 2 ^ 31 * |Y| := by linarith only [htb, hY]
      linarith only [a1, a2, a3, a4, ek', ec, hLX1, hY, abs_nonneg (val T / val X)]
    rw [t1]
    have a := abs_add_le (val s - (val (K X) + val (T / X)) + (val (K X) - LX) +
      (val (T / X) - val T / val X)) (val T / val X - Real.log (1 + val T / val X))
    have b := abs_add_le (val s - (val (K X) + val (T / X)) + (val (K X) - LX))
      (val (T / X) - val T / val X)
    have b' := abs_add_le (val s - (val (K X) + val (T / X))) (val (K X) - LX)
    rw [abs_sub_comm (val T / val X)] at a
    linarith only [a, b, b', es, ek', ec, hl1t, t2, hLX1, hY, htb, abs_nonneg Y]
  have hsb : |val s * val (d64 wInvLn10D)| ≤ 2 ^ 64 := by
    rw [vC, abs_mul, abs_of_pos hcp]
    have := abs_sub_abs_le_abs_sub (val s) Y
    have hYb : |Y| ≤ 1025 := by linarith only [hLX2, hLXb]
    have : |val s| ≤ 2048 := by linarith only [this, hsY, hYb, abs_nonneg Y]
    exact (mul_le_mul this hcl hcp.le (by norm_num)).trans (by norm_num)
  obtain ⟨fr, vr⟩ := mul_ok fs fC hsb
  have er := rn_err (val s * val (d64 wInvLn10D))
  rw [← vr, vC] at er
  refine ⟨fr, ?_⟩
  set lam := 1 / Real.log 10
  have hZ : l10p1 (val x) = Y * lam := l10p1_eq _
  have hlam0 : (0 : ℝ) < lam := by linarith only [hl1]
  have hYZ : |l10p1 (val x)| = |Y| * lam := by rw [hZ, abs_mul, abs_of_pos hlam0]
  have hYb : |Y| ≤ 2304 / 1000 * |l10p1 (val x)| := by
    have := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg Y)
    linarith only [this, hYZ, abs_nonneg Y]
  clear_value s Y lam c LX
  have e1 : |val s * c - Y * c| ≤ 4343 / 10000 * (113 / 100 / 2 ^ 49 * |Y|) := by
    rw [← sub_mul, abs_mul, abs_of_pos hcp, mul_comm (4343 / 10000 : ℝ)]
    exact mul_le_mul hsY hcl hcp.le (by positivity)
  have e2 : |Y * c - l10p1 (val x)| ≤ |Y| / 2 ^ 56 := by
    rw [hZ, ← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hcl0 (abs_nonneg Y)
    linarith only [this]
  have hyc : |val s * c| ≤ |l10p1 (val x)| + 4343 / 10000 * (113 / 100 / 2 ^ 49 * |Y|) +
      |Y| / 2 ^ 56 := by
    have h1 := abs_sub_le (val s * c) (Y * c) (l10p1 (val x))
    have h2 := abs_sub_abs_le_abs_sub (val s * c) (l10p1 (val x))
    have h3 := h2.trans (h1.trans (add_le_add e1 e2))
    linarith only [h3]
  have hulZ := ulp_ge (l10p1 (val x))
  have k4 : (2 : ℝ) ^ (5 : ℤ) * (2 ^ (-53 : ℤ) * |l10p1 (val x)|) = |l10p1 (val x)| / 2 ^ 48 := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num; ring
  have k3 : (2 : ℝ) ^ (5 : ℤ) * (2 ^ (-53 : ℤ) * |l10p1 (val x)|) ≤
      2 ^ (5 : ℤ) * ulp (l10p1 (val x)) :=
    mul_le_mul_of_nonneg_left hulZ (by positivity)
  rw [k4] at k3
  have hZlo : 1 / 2 ^ 23 ≤ |l10p1 (val x)| := by
    rw [hYZ]; nlinarith only [hY, hl1]
  have t1 := abs_sub_le (val ((s * d64 wInvLn10D))) (val s * c) (l10p1 (val x))
  have t2 := abs_sub_le (val s * c) (Y * c) (l10p1 (val x))
  linarith only [t1, t2, er, e1, e2, hyc, hYb, k3, hZlo, abs_nonneg Y]

/-- **`log10p1_p5`**: the fast path where the test holds, within `2^5` ulp, and a faithful `slow`
elsewhere: `Log10p1Spec64`. -/
theorem l10p1m64F_spec {K slow : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (3 : ℤ) * ulp (Real.log (val X)))
    (hs : Log10p1Spec64 slow 0) : Log10p1Spec64 (l10p1m64F K slow) 5 := by
  have hslow : ∀ x, ¬ l1p64Test x = 1#64 → l10p1m64F K slow x = slow x := fun x h => by
    unfold l10p1m64F; rw [ite_eq_right h]
  obtain ⟨hs1, hm1, hlt, hinf, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, fun x h hi => ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p64Test x = 1#64
    · obtain ⟨-, hlo, -, h1'⟩ := l1p64_dom ht
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        have := ((l1p64Test_iff x).1 ht).1; omega
      unfold l10p1m64F; rw [ite_eq_left ht]
      exact l10p1m64_fast hK hx hlo h1' hn
    · rw [hslow x ht]
      obtain ⟨f, e⟩ := hs1 x hx h1
      refine ⟨f, e.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _))
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hm1
  · rw [hslow x (fun ht => by
      obtain ⟨hf, -, -, g⟩ := l1p64_dom ht
      exact h ⟨hf, by linarith only [g]⟩)]
    exact hlt x h hi
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hinf
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p64_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0

end Mathri.Log10p1
