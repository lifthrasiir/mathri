/-
The promises of the faithful binary64 `sinpi`, `cospi` and `tanpi` programs (`Mathri.Pi.ppFn`).
-/
module

public import Mathri.Pi.F64.Red
public import Mathri.Pi.F32.CR.TMD
import Mathri.Pi.F32.Spec
import Mathri.Sin.F64.Fn
import Mathri.Cos.F64.Fn

@[expose] public section

namespace Mathri.Pi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open Mathri.F32 (of_decodes)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The positive path -/

/-- The whole function on a kernel of the reduced `t`, `kt i t`: `ppF ker` is `ppFT (ppKt ker)`. -/
def ppFT (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) : Binary64 → Binary64 :=
  ppFG fn (ppMainG fn (ppRestT kt fn)) (ppTiny fn)

/-- The main path on `a = |x|` before the sign. -/
def ppPos (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) (a : Binary64) : Binary64 :=
  let t := (ppRed a).1
  let i := ppIdx (ppRed a).2
  if ppExact t i then
    ExecFloat.Binary.ofNatBits ((ppTab fn).getD (((i >>> 6) &&& 3#32).toNat % 4) 0).toNat
  else kt i t

private theorem ppMain_eq (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) (ux : BitVec 64) (a : Binary64) :
    ppMainG fn (ppRestT kt fn) ux a = ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppPos kt fn a)) ^^^ ppSgn fn ux).toNat) := by
  unfold ppMainG ppRestT ppPos
  dsimp only
  split_ifs
  · congr 2
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rfl

/-- `t = ±0` from its word. -/
private theorem val_zero_of_word {t : Binary64} (h : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0) : val t = 0 := by
  have hw := toNatBits_lt64 t
  have : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 2 ^ 63 := by omega
  rcases this with e | e <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits t, e]
  · exact_mod_cast (F64.of_decodes (w := 0) (q := 0) (by decide +kernel)).2
  · exact_mod_cast (F64.of_decodes (w := 2 ^ 63) (q := 0) (by decide +kernel)).2

/-- What `ppExact` reads. -/
private theorem ppExact_iff (t : Binary64) (i : BitVec 32) :
    ppExact t i ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ∧ i.toNat % 64 = 0 := by
  unfold ppExact
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (1#64).toNat = 1 from rfl]
  have h1 : i.toNat % 2 ^ 6 % 2 ^ 64 = i.toNat % 64 := by omega
  have h2 : ExecFloat.Binary.toNatBits t % 2 ^ 64 % 2 ^ 63 = ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    omega
  rw [h1, h2, Nat.lt_one_iff, Nat.or_eq_zero_iff]

/-- **The reduced `t`** off the multiples of `1/2`: the reduction is not exact, `|t| ≤ 1/2` is a
multiple of `2^-105`, and `πa = Kπ/128 + tπ/128 + 2πm`. -/
theorem pp_t_in {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52)
    (hn : ∀ n : ℤ, 2 * val a ≠ n) :
    ¬ ppExact (ppRed a).1 (ppIdx (ppRed a).2) ∧ ∃ (K m : ℤ),
      ((ppIdx (ppRed a).2).toNat : ℤ) % 256 = K % 256 ∧ Fin64 (ppRed a).1 ∧
      |val (ppRed a).1| ≤ 1 / 2 ∧ (∃ z : ℤ, val (ppRed a).1 = z * 2 ^ (-105 : ℤ)) ∧
      Real.pi * val a = K * Real.pi / 128 + val (ppRed a).1 * Real.pi / 128 + m * (2 * Real.pi) := by
  obtain ⟨K, m, hidx, hft, htv, hT, -, hz⟩ := ppRed_spec ha hlo hhi
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hne : ¬ ppExact t i := by
    rw [ppExact_iff]; rintro ⟨h0, h64⟩
    have hv := val_zero_of_word h0
    rw [hv] at htv
    have hK : K % 64 = 0 := by omega
    obtain ⟨j, hj⟩ : ∃ j, K = 64 * j := ⟨K / 64, by omega⟩
    apply hn (j + 4 * m)
    rw [hj] at htv; push_cast at htv ⊢; linarith
  exact ⟨hne, K, m, hidx, hft, by rw [htv]; exact hT, hz, by rw [htv]; ring⟩

/-- `|tπ/128| ≤ π/256` for `|t| ≤ 1/2`. -/
theorem pp_r_le {t : ℝ} (htb : |t| ≤ 1 / 2) :
    |t * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
  rw [mul_div_assoc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
  have := Real.pi_pos
  nlinarith

/-- **The kernel's inputs** off the multiples of `1/2`: the double-double `ppRH t + ppRL t` is
`r = πa - Kπ/128 - 2πm` up to `2^-102`, as the kernels ask. -/
theorem pp_ker_in {a : Binary64} (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52)
    (hn : ∀ n : ℤ, 2 * val a ≠ n) :
    ¬ ppExact (ppRed a).1 (ppIdx (ppRed a).2) ∧ ∃ (K m : ℤ) (r : ℝ),
      ((ppIdx (ppRed a).2).toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (ppRH (ppRed a).1) ∧ Fin64 (ppRL (ppRed a).1) ∧ |val (ppRH (ppRed a).1)| ≤ 1 / 80 ∧
      |val (ppRL (ppRed a).1)| ≤ 1 / 2 ^ 51 * |val (ppRH (ppRed a).1)| + 1 / 2 ^ 76 ∧
      (val (ppRH (ppRed a).1) = 0 ∨ 1 / 2 ^ 200 ≤ |val (ppRH (ppRed a).1)|) ∧
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (ppRH (ppRed a).1) + val (ppRL (ppRed a).1) - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 128 ∧
      Real.pi * val a = K * Real.pi / 128 + r + m * (2 * Real.pi) := by
  obtain ⟨hne, K, m, hidx, hft, htb, hz, hX⟩ := pp_t_in ha hlo hhi hn
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppDD_spec hft htb hz
  exact ⟨hne, K, m, _, hidx, frh, frl, hh, hl, hrh0, pp_r_le htb, hred, hX⟩

/-- **A kernel's promise for `fn`** on a double-double within `ε·|r| + δ` of `r`: from the other
facts `pp_ker_in` gives off the multiples of `1/2`, a finite result within `2^p` ulps of `sin(πA)`,
`cos(πA)` or `tan(πA)`. -/
def PPKerOKe (fn : PiFn) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) (ε δ : ℝ) :
    Prop :=
  ∀ {i : BitVec 32} {K m : ℤ} {rh rl : Binary64} {A r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ ε * |r| + δ →
    Real.pi * A = K * Real.pi / 128 + r + m * (2 * Real.pi) →
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - pifR fn A| ≤ 2 ^ p * ulp (pifR fn A)

/-- **A kernel's promise for `fn`** on the double-double `ppRH t + ppRL t` (`ppDD_spec`). -/
def PPKerOK (fn : PiFn) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  PPKerOKe fn ker p (1 / 2 ^ 102) (1 / 2 ^ 128)

/-- **A double-double's promise**: on the reduced `t` of `pp_t_in`, `dd t` is `t·π/128` within
`ε` relative and `δ` absolute, its low part at most `2^-51` of the high one and `lam`, with the other
bounds the kernels ask. -/
def PPDDOKl (dd : Binary64 → Binary64 × Binary64) (lam ε δ : ℝ) : Prop :=
  ∀ {t : Binary64}, Fin64 t → |val t| ≤ 1 / 2 → (∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ)) →
    Fin64 (dd t).1 ∧ Fin64 (dd t).2 ∧ |val (dd t).1| ≤ 1 / 80 ∧
      |val (dd t).2| ≤ 1 / 2 ^ 51 * |val (dd t).1| + lam ∧
      (val (dd t).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t).1|) ∧
      |val (dd t).1 + val (dd t).2 - val t * Real.pi / 128| ≤ ε * |val t * Real.pi / 128| + δ

/-- `PPDDOKl` at the `lam = 2^-76` most kernels take. -/
abbrev PPDDOK (dd : Binary64 → Binary64 × Binary64) (ε δ : ℝ) : Prop := PPDDOKl dd (1 / 2 ^ 76) ε δ

theorem ppDDT_ok : PPDDOKl (fun t => (ppRH t, ppRL t)) (1 / 2 ^ 84) (1 / 2 ^ 102) (1 / 2 ^ 135) :=
  fun ht htb hz => ppDD_specT ht htb hz

theorem ppDD_ok : PPDDOK (fun t => (ppRH t, ppRL t)) (1 / 2 ^ 102) (1 / 2 ^ 128) :=
  fun ht htb hz => ppDD_spec ht htb hz

/-- A double-double's promise holds at any larger `ε` and `δ`. -/
theorem PPDDOK.mono {dd : Binary64 → Binary64 × Binary64} {ε δ ε' δ' : ℝ} (h : PPDDOK dd ε δ)
    (hε : ε ≤ ε') (hδ : δ ≤ δ') : PPDDOK dd ε' δ' := by
  intro t ht htb hz
  obtain ⟨f1, f2, h1, h2, h0, he⟩ := h ht htb hz
  exact ⟨f1, f2, h1, h2, h0, he.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (abs_nonneg _)) hδ)⟩

/-- **A `tan` kernel's promise** on a double-double within `ε·|r| + δ` of `r = x - Kπ/128`: a
non-finite value (the test failed) or a value `R`-related to `tan x`. -/
def TanKerOKe (R : Binary64 → ℝ → Prop) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (ε δ : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ ε * |x - K * Real.pi / 128| + δ →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ R (ker i rh rl) (Real.tan x)

/-- **A kernel's promise on the reduced `t`** for `fn`: from the facts `pp_t_in` gives off the
multiples of `1/2`, a finite result within `2^p` ulps. A kernel on a double-double of `t` meets it
when the double-double meets what the kernel asks (`ppKt_ok`). -/
def PPKtOK (fn : PiFn) (kt : BitVec 32 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {K m : ℤ} {t : Binary64} {A : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 t → |val t| ≤ 1 / 2 → (∃ z : ℤ, val t = z * 2 ^ (-105 : ℤ)) →
    Real.pi * A = K * Real.pi / 128 + val t * Real.pi / 128 + m * (2 * Real.pi) →
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| →
    Fin64 (kt i t) ∧ |val (kt i t) - pifR fn A| ≤ 2 ^ p * ulp (pifR fn A)

/-- A kernel on a double-double keeps its promise on `t`. -/
theorem ppKtD_ok {fn : PiFn} {dd : Binary64 → Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε δ : ℝ} (hd : PPDDOK dd ε δ)
    (hk : PPKerOKe fn ker p ε δ) : PPKtOK fn (ppKtD dd ker) p := by
  intro i K m t A hidx hft htb hz hX hS hC
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd hft htb hz
  exact hk hidx frh frl hh hl hrh0 (pp_r_le htb) hred hX hS hC

/-- A kernel on `ppRH t + ppRL t` keeps its promise on `t`. -/
private theorem ppKt_ok {fn : PiFn} {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : PPKerOK fn ker p) : PPKtOK fn (ppKt ker) p :=
  ppKtD_ok ppDD_ok hk

/-- The facts a `sin` kernel asks of the reduction, from those `PPKerOK` gives. -/
private theorem pp_d1_in {rh rl : Binary64} {r ε ε' δ : ℝ} (hε : ε' ≤ ε) (hδ : δ ≤ 1 / 2 ^ 125)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76)
    (hred : |val rh + val rl - r| ≤ ε' * |r| + δ) :
    |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 ∧
      |val rh + val rl - r| ≤ ε * |r| + 1 / 2 ^ 125 := by
  have := abs_nonneg (val rh)
  have := mul_le_mul_of_nonneg_right hε (abs_nonneg r)
  constructor <;> linarith

/-- **`sinpi` on a `sin` kernel** at the entry `K`. -/
theorem ppKerOKe_sin {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε ε' δ : ℝ}
    (hd : D1KerOK ker p ε) (hε : ε' ≤ ε) (hδ : δ ≤ 1 / 2 ^ 125) : PPKerOKe .sin ker p ε' δ := by
  intro i K m rh rl A r hidx frh frl hh hl hrh0 hrb hred hX hS _
  obtain ⟨hl', hred'⟩ := pp_d1_in hε hδ hl hred
  have hsX : Real.sin (Real.pi * A) = Real.sin (K * Real.pi / 128 + r) := by
    rw [hX, Real.sin_add_int_mul_two_pi]
  exact hd hidx frh frl hh hl' hrh0 hsX hrb hred' hS

/-- **`cospi` on a `sin` kernel** at the entry `K + 64`. -/
theorem ppKerOKe_cos {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε ε' δ : ℝ}
    (hd : D1KerOK ker p ε) (hε : ε' ≤ ε) (hδ : δ ≤ 1 / 2 ^ 125) :
    PPKerOKe .cos (fun i => ker (i + 64#32)) p ε' δ := by
  intro i K m rh rl A r hidx frh frl hh hl hrh0 hrb hred hX _ hC
  obtain ⟨hl', hred'⟩ := pp_d1_in hε hδ hl hred
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A + Real.pi / 2)| := by
    rw [Real.sin_add_pi_div_two]; exact hC
  have hsX : Real.sin (Real.pi * A + Real.pi / 2) =
      Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
    rw [hX]; push_cast
    rw [show K * Real.pi / 128 + r + m * (2 * Real.pi) + Real.pi / 2 =
      (K + 64) * Real.pi / 128 + r + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
  have h := hd (idx_add64 hidx) frh frl hh hl' hrh0 hsX hrb hred' hS'
  rw [Real.sin_add_pi_div_two] at h
  exact h

theorem ppKerOK_sin {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ}
    (hd : D1KerOK ker p ε) (hε : 1 / 2 ^ 102 ≤ ε) : PPKerOK .sin ker p :=
  ppKerOKe_sin hd hε (by norm_num)

theorem ppKerOK_cos {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ}
    (hd : D1KerOK ker p ε) (hε : 1 / 2 ^ 102 ≤ ε) : PPKerOK .cos (fun i => ker (i + 64#32)) p :=
  ppKerOKe_cos hd hε (by norm_num)

/-- **`tanpi` on a `tan` kernel.** -/
theorem ppKerOK_tan {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : TanKerOK ker p) : PPKerOK .tan ker p := by
  intro i K m rh rl A r hidx frh frl hh hl hrh0 hrb hred hX hS hC
  set x := Real.pi * A - m * (2 * Real.pi) with hx
  have hxr : x - K * Real.pi / 128 = r := by rw [hx, hX]; ring
  have hsx : Real.sin x = Real.sin (Real.pi * A) := by rw [hx, Real.sin_sub_int_mul_two_pi]
  have hcx : Real.cos x = Real.cos (Real.pi * A) := by rw [hx, Real.cos_sub_int_mul_two_pi]
  have htx : Real.tan x = Real.tan (Real.pi * A) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsx, hcx]
  have h := hk (i := i) (K := K) (x := x) hidx frh frl hh hl hrh0 (by rw [hxr]; exact hrb)
    (by rw [hxr]; exact hred) (by rw [hsx]; exact hS) (by rw [hcx]; exact hC)
  rw [htx] at h
  exact h

/-- **The positive path off the multiples of `1/2`** is within `2^p` ulps. -/
private theorem ppPos_acc (fn : PiFn) {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : PPKtOK fn kt p) {a : Binary64}
    (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52)
    (hn : ∀ n : ℤ, 2 * val a ≠ n) :
    Fin64 (ppPos kt fn a) ∧ |val (ppPos kt fn a) - pifR fn (val a)| ≤ 2 ^ p * ulp (pifR fn (val a)) := by
  obtain ⟨hne, K, m, hidx, hft, htb, hz, hX⟩ := pp_t_in ha hlo hhi hn
  have ep : ppPos kt fn a = kt (ppIdx (ppRed a).2) (ppRed a).1 := by
    unfold ppPos; exact ite_eq_right_of_eq_false _ _ (eq_false hne)
  rw [ep]
  have hgA := onGrid_val ha
  have hA0 : 0 ≤ val a := le_trans (two_zpow_pos _).le hlo
  exact hk hidx hft htb hz hX
    (sin_pi_lower64 hgA hlo (fun n h => hn (2 * n) (by rw [h]; push_cast; ring)))
    (cos_pi_lower64 hgA hA0 (fun n h => hn (2 * n + 1) (by rw [h]; push_cast; ring)))

/-! ## The exact points -/

set_option maxHeartbeats 1000000 in
/-- **At `2a = n`** the reduction is exact and reads the table at `n mod 4`. -/
private theorem pp_exact_point {a : Binary64} (ha : Fin64 a)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52) {n : ℤ} (hn : 2 * val a = n) :
    ppExact (ppRed a).1 (ppIdx (ppRed a).2) ∧
      ((ppIdx (ppRed a).2 >>> 6) &&& 3#32).toNat % 4 = (n % 4).toNat := by
  obtain ⟨K, m, hidx, hft, htv, hT, -, -⟩ := ppRed_spec ha hlo hhi
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have hL : 128 * (val a - 2 * m) = ((64 * (n - 4 * m) : ℤ) : ℝ) := by
    push_cast; rw [← hn]; ring
  have hK : K = 64 * (n - 4 * m) := by
    rw [hL] at hT
    have : |((64 * (n - 4 * m) - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast at hT ⊢; exact hT
    have h1 : |(64 * (n - 4 * m) - K : ℤ)| < 1 := by
      have : |((64 * (n - 4 * m) - K : ℤ) : ℝ)| < 1 := by linarith
      exact_mod_cast this
    rw [abs_lt] at h1; omega
  have ht0 : val t = 0 := by rw [htv, hL, hK]; simp
  have hw0 : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    rcases eq_zero_word hft ht0 with e | e <;> rw [e,
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)] <;> norm_num
  have hex : ppExact t i := by
    rw [ppExact_iff]; refine ⟨hw0, ?_⟩; omega
  refine ⟨hex, ?_⟩
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **At `2a = n`** the positive path reads the table at `n mod 4`. -/
theorem ppPos_exact (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {a : Binary64} (ha : Fin64 a)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52) {n : ℤ} (hn : 2 * val a = n) :
    ppPos kt fn a = ExecFloat.Binary.ofNatBits ((ppTab fn).getD (n % 4).toNat 0).toNat := by
  obtain ⟨hex, hix⟩ := pp_exact_point ha hlo hhi hn
  unfold ppPos
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex), hix]

/-- **At `2a = n`** the main path reads the table at `n mod 4`, whatever its rest. -/
theorem ppMainG_exact (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (ux : BitVec 64) {a : Binary64} (ha : Fin64 a)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52) {n : ℤ} (hn : 2 * val a = n) :
    ppMainG fn rest ux a =
      ExecFloat.Binary.ofNatBits ((ppTab fn).getD (n % 4).toNat 0 ^^^ ppSgn fn ux).toNat := by
  obtain ⟨hex, hix⟩ := pp_exact_point ha hlo hhi hn
  unfold ppMainG
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex), hix]

/-- `sin` and `cos` at a multiple of `π/2`. -/
private theorem trig_half (n : ℤ) :
    (n % 4 = 0 → Real.sin (Real.pi * (n / 2)) = 0 ∧ Real.cos (Real.pi * (n / 2)) = 1) ∧
    (n % 4 = 1 → Real.sin (Real.pi * (n / 2)) = 1 ∧ Real.cos (Real.pi * (n / 2)) = 0) ∧
    (n % 4 = 2 → Real.sin (Real.pi * (n / 2)) = 0 ∧ Real.cos (Real.pi * (n / 2)) = -1) ∧
    (n % 4 = 3 → Real.sin (Real.pi * (n / 2)) = -1 ∧ Real.cos (Real.pi * (n / 2)) = 0) := by
  have e : ∀ r : ℤ, n = 4 * (n / 4) + r → Real.pi * (n / 2) = r * Real.pi / 2 + (n / 4 : ℤ) * (2 * Real.pi) := by
    intro r h
    have : (n : ℝ) = 4 * ((n / 4 : ℤ) : ℝ) + r := by exact_mod_cast h
    rw [this]; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e 0 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; simp
  · rw [e 1 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; simp
  · rw [e 2 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    push_cast; rw [show 2 * Real.pi / 2 = Real.pi by ring]; simp
  · rw [e 3 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    push_cast
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi]
    simp

theorem one_decodes64 : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact_mod_cast this

theorem mone_decodes64 : Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = -1 := by
  have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact_mod_cast this

/-- **At `2a = n` off the zeros and poles** the positive path is the exact value. -/
theorem ppPos_exact_acc (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {a : Binary64} (ha : Fin64 a)
    (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52) {n : ℤ} (hn : 2 * val a = n)
    (hns : ¬ pifSpecial fn (val a)) :
    Fin64 (ppPos kt fn a) ∧ val (ppPos kt fn a) = pifR fn (val a) := by
  rw [ppPos_exact kt fn ha hlo hhi hn]
  have hA : val a = n / 2 := by linarith
  obtain ⟨h0, h1, h2, h3⟩ := trig_half n
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hevn : ∀ k : ℤ, n = 2 * k → val a = k := fun k hk => by rw [hA, hk]; push_cast; ring
  have hodd : ∀ k : ℤ, n = 2 * k + 1 → val a = k + 1 / 2 := fun k hk => by rw [hA, hk]; push_cast; ring
  cases fn with
  | sin =>
    simp only [pifSpecial] at hns
    simp only [pifR, hA]
    rcases hr with h | h | h | h
    · exact absurd ⟨n / 2, hevn _ (by omega)⟩ hns
    · rw [(h1 h).1, h]; exact one_decodes64
    · exact absurd ⟨n / 2, hevn _ (by omega)⟩ hns
    · rw [(h3 h).1, h]; exact mone_decodes64
  | cos =>
    simp only [pifSpecial] at hns
    simp only [pifR, hA]
    rcases hr with h | h | h | h
    · rw [(h0 h).2, h]; exact one_decodes64
    · exact absurd ⟨n / 2, hodd _ (by omega)⟩ hns
    · rw [(h2 h).2, h]; exact mone_decodes64
    · exact absurd ⟨n / 2, hodd _ (by omega)⟩ hns
  | tan => exact absurd ⟨n, hn⟩ hns

/-! ## Tiny inputs -/

private theorem pi_rn_err : |(7074237752028440 / 2 ^ 51 : ℝ) - Real.pi| ≤ 123 / 10 ^ 18 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- `RN(x·RN(π))` is within one ulp of a value within `2^-100` relative of `πx`. -/
private theorem tiny_mulpi {x : Binary64} (hx : Fin64 x) (hs : |val x| < 1 / 2 ^ 60) {R : ℝ}
    (hR : |R - Real.pi * val x| ≤ 1 / 2 ^ 100 * |Real.pi * val x|) :
    Fin64 (x * ExecFloat.Binary.ofNatBits wPI) ∧
      |val (x * ExecFloat.Binary.ofNatBits wPI) - R| ≤ ulp R := by
  obtain ⟨-, -, -, -, -, ⟨hPf, hPv⟩⟩ := ppConsts
  push_cast at hPv
  set X := val x
  have hpi := pi_rn_err
  have hp3 : 3 < Real.pi := Real.pi_gt_three
  have hp4 : Real.pi < 4 := Real.pi_lt_four
  have hX0 := abs_nonneg X
  have hy : |Real.pi * X| = Real.pi * |X| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hf : Fin64 (x * ExecFloat.Binary.ofNatBits wPI) := mul_fin hx hPf (by
    rw [hPv]; refine fin_le ?_; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7074237752028440 / 2 ^ 51)]
    nlinarith)
  refine ⟨hf, ?_⟩
  rw [mul_val hf, hPv]
  refine faithful ?_
  have e1 : |X * (7074237752028440 / 2 ^ 51) - Real.pi * X| ≤ |X| * (123 / 10 ^ 18) := by
    rw [show X * (7074237752028440 / 2 ^ 51) - Real.pi * X = X * ((7074237752028440 / 2 ^ 51) - Real.pi) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_left hpi hX0
  have hRlo : Real.pi * |X| * (1 - 1 / 2 ^ 100) ≤ |R| := by
    have := abs_sub_abs_le_abs_sub (Real.pi * X) R
    rw [abs_sub_comm] at this; rw [hy] at this hR; nlinarith
  have hu := half_ulp64 R
  have := abs_sub_le (X * (7074237752028440 / 2 ^ 51)) (Real.pi * X) R
  rw [abs_sub_comm (Real.pi * X) R] at this
  rw [hy] at hR
  change |X * _ - R| ≤ _
  nlinarith

/-- A bound of `2^-110` is one of `2^-100`. -/
private theorem rel110_100 {a b : ℝ} (h : |a - b| ≤ 1 / 2 ^ 110 * |b|) : |a - b| ≤ 1 / 2 ^ 100 * |b| :=
  h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

theorem tiny_sin {X : ℝ} (hs : |X| < 1 / 2 ^ 60) :
    |Real.sin (Real.pi * X) - Real.pi * X| ≤ 1 / 2 ^ 110 * |Real.pi * X| := by
  set y := Real.pi * X
  have hy : |y| ≤ 1 / 2 ^ 58 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg X]
  have hb := Real.sin_bound (hy.trans (by norm_num))
  have ha := abs_nonneg y
  have h2 : |y| ^ 2 ≤ 1 / 2 ^ 116 := by
    calc |y| ^ 2 ≤ (1 / 2 ^ 58) ^ 2 := pow_le_pow_left₀ ha hy 2
      _ = 1 / 2 ^ 116 := by norm_num
  have e3 : |y ^ 3 / 6| = |y| ^ 2 * |y| / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; ring
  have e5 : |y| ^ 5 = (|y| ^ 2) ^ 2 * |y| := by ring
  have h3 : |y ^ 3 / 6| ≤ 1 / 2 ^ 111 * |y| := by rw [e3]; nlinarith
  have h5 : |y| ^ 5 / 100 ≤ 1 / 2 ^ 111 * |y| := by rw [e5]; nlinarith
  have := abs_sub_le (Real.sin y) (y - y ^ 3 / 6) y
  rw [show y - y ^ 3 / 6 - y = -(y ^ 3 / 6) by ring, abs_neg] at this
  linarith

theorem tiny_tan {X : ℝ} (hs : |X| < 1 / 2 ^ 60) :
    |Real.tan (Real.pi * X) - Real.pi * X| ≤ 1 / 2 ^ 110 * |Real.pi * X| := by
  set y := Real.pi * X
  have hy : |y| ≤ 1 / 2 ^ 58 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg X]
  obtain ⟨hb, -⟩ := tan_sub_le (hy.trans (by norm_num))
  have ha := abs_nonneg y
  have h2 : |y| ^ 2 ≤ 1 / 2 ^ 116 := by
    calc |y| ^ 2 ≤ (1 / 2 ^ 58) ^ 2 := pow_le_pow_left₀ ha hy 2
      _ ≤ 1 / 2 ^ 116 := by norm_num
  have : 7 / 20 * |y| ^ 3 ≤ 1 / 2 ^ 110 * |y| := by
    have e : |y| ^ 3 = |y| ^ 2 * |y| := by ring
    rw [e]; nlinarith
  linarith

private theorem tiny_cos {X : ℝ} (hs : |X| < 1 / 2 ^ 60) : |1 - Real.cos (Real.pi * X)| ≤ ulp (Real.cos (Real.pi * X)) := by
  set y := Real.pi * X
  have hy : |y| ≤ 1 / 2 ^ 58 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg X]
  have hb := Real.cos_bound (hy.trans (by norm_num))
  have ha := abs_nonneg y
  have h2 : |y| ^ 2 ≤ 1 / 2 ^ 116 := by
    calc |y| ^ 2 ≤ (1 / 2 ^ 58) ^ 2 := pow_le_pow_left₀ ha hy 2
      _ = 1 / 2 ^ 116 := by norm_num
  have h4 : |y| ^ 4 ≤ 1 / 2 ^ 116 := by
    have : |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hc : |1 - Real.cos y| ≤ 1 / 2 ^ 114 := by
    rw [abs_le] at hb ⊢; constructor <;> nlinarith
  have hcl : 1 / 2 ≤ |Real.cos y| := by
    rw [abs_le] at hc; rw [abs_of_pos (by linarith)]; linarith
  have hu := ulp_ge (Real.cos y)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith

/-! ## The branches of the whole function -/

set_option maxRecDepth 10000 in
theorem ppFG_nan (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64) (tiny : Binary64 → Binary64)
    {x : Binary64} (hx : ¬ Fin64 x) : ExecFloat.Binary.isNaN (ppFG fn main tiny x) = true := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  unfold ppFG; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
  simp only [hf1, ↓reduceIte]
  decide

private theorem ppF_nan (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64} (hx : ¬ Fin64 x) :
    ExecFloat.Binary.isNaN (ppFT kt fn x) = true := ppFG_nan fn _ _ hx

set_option maxRecDepth 10000 in
theorem ppFG_tiny (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64) (tiny : Binary64 → Binary64)
    {x : Binary64} (hx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    ppFG fn main tiny x = tiny x ∧ |val x| < 1 / 2 ^ 60 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hf2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 := by omega
  refine ⟨?_, ?_⟩
  · unfold ppFG; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl,
      show (0x3c30000000000000#64).toNat = 963 * 2 ^ 52 from rfl]
    simp only [hf1, hf2, h, ↓reduceIte]
  · have := abs_lt_of_word hx (T := 963) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((963 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 60 by norm_num] at this
    exact this

private theorem ppF_tiny (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    ppFT kt fn x = ppTiny fn x ∧ |val x| < 1 / 2 ^ 60 := ppFG_tiny fn _ _ hx h

/-- `|x|` as the main path reads it. -/
noncomputable def absW (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63)

set_option maxRecDepth 10000 in
theorem ppFG_main (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64) (tiny : Binary64 → Binary64)
    {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52) :
    ppFG fn main tiny x = main (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (absW x) ∧
      Fin64 (absW x) ∧ val (absW x) = |val x| ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 52 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hh : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52 := by omega
  obtain ⟨haf, hav⟩ := absw_spec hx (by omega)
  refine ⟨?_, haf, hav, ?_, ?_⟩
  · unfold ppFG; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl,
      show (0x3c30000000000000#64).toNat = 963 * 2 ^ 52 from rfl]
    simp only [hf1, h2, hh, ↓reduceIte]
    rfl
  · have := (le_abs_of_word hx (T := 963) (by norm_num) (by omega)).1
    rwa [show ((963 : ℕ) - 1023 : ℤ) = -60 by norm_num] at this
  · have := abs_lt_of_word hx (T := 1075) (by norm_num) (by omega)
    rwa [show (2 : ℝ) ^ ((1075 : ℕ) - 1023 : ℤ) = 2 ^ 52 by norm_num] at this

private theorem ppF_main (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52) :
    ppFT kt fn x = ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppPos kt fn (absW x))) ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat) ∧
      Fin64 (absW x) ∧ val (absW x) = |val x| ∧ (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| ∧ |val x| < 2 ^ 52 := by
  obtain ⟨e, h⟩ := ppFG_main fn (ppMainG fn (ppRestT kt fn)) (ppTiny fn) hx h1 h2
  exact ⟨e.trans (ppMain_eq kt fn _ _), h⟩

set_option maxRecDepth 10000 in
theorem ppFG_big (fn : PiFn) (main : BitVec 64 → Binary64 → Binary64) (tiny : Binary64 → Binary64)
    {x : Binary64} (hx : Fin64 x) (h : 1075 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ppFG fn main tiny x = ppBig fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ∧ 2 ^ 52 ≤ |val x| := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hh : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52 := by omega
  refine ⟨?_, ?_⟩
  · unfold ppFG; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      show (0x4330000000000000#64).toNat = 1075 * 2 ^ 52 from rfl]
    simp only [hf1, hh, ↓reduceIte]
  · have := (le_abs_of_word hx (T := 1075) (by norm_num) (by omega)).1
    rwa [show (2 : ℝ) ^ ((1075 : ℕ) - 1023 : ℤ) = 2 ^ 52 by norm_num] at this

private theorem ppF_big (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64} (hx : Fin64 x)
    (h : 1075 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ppFT kt fn x = ppBig fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) ∧ 2 ^ 52 ≤ |val x| := ppFG_big fn _ _ hx h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- At `|x| ≥ 2^52`, `x` is an integer and `ppPar` its parity. -/
theorem big_int {x : Binary64} (hx : Fin64 x) (hb : (2 : ℝ) ^ 52 ≤ |val x|) :
    ∃ N : ℤ, val x = N ∧
      (ppPar (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat = N.natAbs % 2 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) 52 (by exact_mod_cast hb)
  rw [show (52 - 52 : ℤ) = 0 by norm_num, zpow_zero, mul_one] at hn
  refine ⟨n, hn, ?_⟩
  unfold ppPar
  rw [F64.word64_abs_toNat, show (0x4340000000000000#64).toNat = 1076 * 2 ^ 52 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1076 * 2 ^ 52
  · simp only [hs, ↓reduceIte]
    have hlt := abs_lt_of_word hx (T := 1076) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1076 : ℕ) - 1023 : ℤ) = 2 ^ 53 by norm_num] at hlt
    have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0 := by
      by_contra h0
      have := abs_lt_of_word hx (T := 1) (by norm_num) (by omega)
      have : (2 : ℝ) ^ ((1 : ℕ) - 1023 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) ≤ 2 ^ 52 by norm_num]
    obtain ⟨haf, hav⟩ := absw_spec hx he
    have hna : val (absW x) = (n.natAbs : ℤ) := by
      unfold absW; rw [hav, hn]; push_cast; rfl
    have hr := toNatBits_int (absW x) haf (n.natAbs : ℤ) hna (by
      have : (2 : ℝ) ^ 52 ≤ ((n.natAbs : ℤ) : ℝ) := by rw [← hna]; unfold absW; rw [hav]; exact hb
      exact_mod_cast this) (by
      have : ((n.natAbs : ℤ) : ℝ) < 2 ^ 53 := by rw [← hna]; unfold absW; rw [hav]; exact hlt
      exact_mod_cast this)
    have hwa : ExecFloat.Binary.toNatBits (absW x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
    rw [hwa] at hr
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp only [hs, ↓reduceIte]
    have hge := (le_abs_of_word hx (T := 1076) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((1076 : ℕ) - 1023 : ℤ) = 2 ^ 53 by norm_num] at hge
    obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) 53 (by exact_mod_cast hge)
    rw [show (53 - 52 : ℤ) = 1 by norm_num, zpow_one, hn] at hk
    have : n = k * 2 := by exact_mod_cast hk
    rw [this]; simp; omega

/-! ## The accuracy off the zeros and poles -/

private theorem ulp_nonneg64 (v : ℝ) : 0 ≤ ulp v :=
  le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)) (ulp_ge v)

private theorem acc_exact {p : ℤ} {d : Binary64} {v : ℝ} (hf : Fin64 d) (hv : val d = v) :
    Acc64 (some p) d v := by
  refine ⟨hf, ?_⟩
  show |val d - v| ≤ (2 : ℝ) ^ p * ulp v
  rw [hv, sub_self, abs_zero]; exact mul_nonneg (zpow_pos (by norm_num) _).le (ulp_nonneg64 v)

private theorem acc_of {p : ℤ} {d : Binary64} {v : ℝ} (hf : Fin64 d) (h : |val d - v| ≤ 2 ^ p * ulp v) :
    Acc64 (some p) d v :=
  ⟨hf, h⟩

/-- A faithful result is within `2^p` ulps for `p ≥ 0`. -/
private theorem acc_of1 {p : ℤ} (hp : 0 ≤ p) {d : Binary64} {v : ℝ} (hf : Fin64 d) (h : |val d - v| ≤ ulp v) :
    Acc64 (some p) d v :=
  acc_of hf (h.trans (le_mul_of_one_le_left (ulp_nonneg64 v) (one_le_zpow₀ (by norm_num) hp)))

private theorem acc_neg64 {p : ℤ} {d : Binary64} {v : ℝ} (h : Acc64 (some p) d v) : Acc64 (some p) (-d) (-v) := by
  obtain ⟨hf, h⟩ := h
  refine ⟨neg_fin hf, ?_⟩
  show |val (-d) - -v| ≤ (2 : ℝ) ^ p * ulp (-v)
  rw [val_neg hf, F64.ulp_neg, show -val d - -v = -(val d - v) by ring, abs_neg]
  exact h

private theorem xor_zero_eq (d : Binary64) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^ 0#64).toNat) : Binary64) = d := by
  rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 d),
    ExecFloat.Binary.ofNatBits_toNatBits]

private theorem pifR_cos_abs (X : ℝ) : pifR .cos |X| = pifR .cos X := by
  simp only [pifR]
  rcases abs_choice X with h | h <;> rw [h]
  rw [mul_neg, Real.cos_neg]

set_option maxHeartbeats 1000000 in
/-- **The positive path is within `2^p` ulps** off the zeros and poles. -/
private theorem ppPos_acc' (fn : PiFn) {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : PPKtOK fn kt p) {a : Binary64}
    (ha : Fin64 a) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ val a) (hhi : val a < 2 ^ 52)
    (hns : ¬ pifSpecial fn (val a)) : Acc64 (some p) (ppPos kt fn a) (pifR fn (val a)) := by
  by_cases h2 : ∃ n : ℤ, 2 * val a = n
  · obtain ⟨n, hn⟩ := h2
    obtain ⟨hf, hv⟩ := ppPos_exact_acc kt fn ha hlo hhi hn hns
    exact acc_exact hf hv
  · obtain ⟨hf, he⟩ := ppPos_acc fn hk ha hlo hhi (fun n h => h2 ⟨n, h⟩)
    exact acc_of hf he

set_option maxRecDepth 10000 in
/-- `cospi` at an integer `|x| ≥ 2^52`: `±1`, exactly. -/
theorem ppBig_cos {x : Binary64} (hx : Fin64 x) (hb : (2 : ℝ) ^ 52 ≤ |val x|) :
    Fin64 (ppBig .cos (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      val (ppBig .cos (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) = pifR .cos (val x) := by
  obtain ⟨N, hN, hpar⟩ := big_int hx hb
  simp only [ppBig, pifR, hN]
  obtain ⟨h0, -, h2, -⟩ := trig_half (2 * N)
  have ec : Real.pi * (N : ℝ) = Real.pi * (((2 * N : ℤ) : ℝ) / 2) := by push_cast; ring
  have hp2 := Int.emod_two_eq_zero_or_one N
  set P := ppPar (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  rcases (by omega : N.natAbs % 2 = 0 ∨ N.natAbs % 2 = 1) with hq | hq
  · have : P = 0#64 := BitVec.eq_of_toNat_eq (by rw [hpar, hq]; rfl)
    rw [this, ec, (h0 (by omega)).2]
    exact one_decodes64
  · have : P = 1#64 := BitVec.eq_of_toNat_eq (by rw [hpar, hq]; rfl)
    rw [this, ec, (h2 (by omega)).2]
    exact mone_decodes64

set_option maxRecDepth 10000 in
/-- **The sign of the main path**: from `d` worth `R(f(|x|))`, for an odd `R`, the word with the
sign `ppSgn` is worth `R(f(x))`. -/
theorem sgn_val (fn : PiFn) {R : ℝ → ℝ} (hR : ∀ v, R (-v) = -R v) {x d : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hd : Fin64 d)
    (hv : val d = R (pifR fn |val x|)) :
    Fin64 (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat) : Binary64) =
        R (pifR fn (val x)) := by
  obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 963) (by norm_num) (by omega)
  cases fn with
  | cos =>
    rw [show ppSgn .cos (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) = 0#64 from rfl, xor_zero_eq,
      ← pifR_cos_abs]
    exact ⟨hd, hv⟩
  | sin =>
    rw [show ppSgn .sin (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 from rfl, xor_sign_eq]
    split_ifs with hs
    · rw [abs_of_nonneg (hpos hs)] at hv; exact ⟨hd, hv⟩
    · refine ⟨neg_fin hd, ?_⟩
      rw [val_neg hd, hv, abs_of_nonpos (hneg (by omega)), pifR_neg (by decide), hR, neg_neg]
  | tan =>
    rw [show ppSgn .tan (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 from rfl, xor_sign_eq]
    split_ifs with hs
    · rw [abs_of_nonneg (hpos hs)] at hv; exact ⟨hd, hv⟩
    · refine ⟨neg_fin hd, ?_⟩
      rw [val_neg hd, hv, abs_of_nonpos (hneg (by omega)), pifR_neg (by decide), hR, neg_neg]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- **The accuracy off the zeros and poles.** -/
private theorem ppF_acc (fn : PiFn) {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : PPKtOK fn kt p) (hp : 0 ≤ p) {x : Binary64}
    (hx : Fin64 x) (hns : ¬ pifSpecial fn (val x)) : Acc64 (some p) (ppFT kt fn x) (pifR fn (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppF_tiny kt fn hx ht
    rw [e]
    cases fn with
    | sin =>
      have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
      obtain ⟨hf, he⟩ := tiny_mulpi hx hs (rel110_100 (tiny_sin hs))
      exact acc_of1 hp hf he
    | tan =>
      obtain ⟨hf, he⟩ := tiny_mulpi hx hs (rel110_100 (tiny_tan hs))
      exact acc_of1 hp hf he
    | cos =>
      obtain ⟨hf, hv⟩ := one_decodes64
      refine acc_of1 hp hf ?_
      show |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _| ≤ _
      rw [hv]; exact tiny_cos hs
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · obtain ⟨e, haf, hav, hlo, hhi⟩ := ppF_main kt fn hx (by omega) hm
    rw [e]
    have hnsA := pifSpecial_abs hns
    rw [← hav] at hnsA hlo hhi
    have hq := ppPos_acc' fn hk haf hlo hhi hnsA
    rw [hav] at hq
    obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 963) (by norm_num) (by omega)
    cases fn with
    | cos =>
      show Acc64 (some p) (ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppPos kt .cos (absW x))) ^^^ 0#64).toNat)) _
      rw [xor_zero_eq, ← pifR_cos_abs]; exact hq
    | sin =>
      show Acc64 (some p) (ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppPos kt .sin (absW x))) ^^^
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat)) _
      rw [xor_sign_eq]
      split_ifs with hs
      · rwa [abs_of_nonneg (hpos hs)] at hq
      · have := acc_neg64 hq
        rwa [← pifR_neg (by decide), abs_of_nonpos (hneg (by omega)), neg_neg] at this
    | tan =>
      show Acc64 (some p) (ExecFloat.Binary.ofNatBits
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ppPos kt .tan (absW x))) ^^^
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat)) _
      rw [xor_sign_eq]
      split_ifs with hs
      · rwa [abs_of_nonneg (hpos hs)] at hq
      · have := acc_neg64 hq
        rwa [← pifR_neg (by decide), abs_of_nonpos (hneg (by omega)), neg_neg] at this
  · obtain ⟨e, hb⟩ := ppF_big kt fn hx (by omega)
    obtain ⟨N, hN, hpar⟩ := big_int hx hb
    rw [e]
    cases fn with
    | sin => exact absurd ⟨N, hN⟩ hns
    | tan => exact absurd ⟨2 * N, by rw [hN]; push_cast; ring⟩ hns
    | cos =>
      obtain ⟨hf, hv⟩ := ppBig_cos hx hb
      exact acc_exact hf hv

/-! ## The zeros and poles -/

private theorem sgn_word {fn : PiFn} (hfn : fn ≠ .cos) (x d : Binary64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat) : Binary64) =
      ExecFloat.Binary.toNatBits d ^^^ (ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63) := by
  have hw := toNatBits_lt64 x
  have hd := toNatBits_lt64 d
  have e : ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 := by
    cases fn <;> first | rfl | exact absurd rfl hfn
  rw [e, F64.sp64_sign_mask _ hw, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
    change _ < 2 ^ 64; exact BitVec.isLt _)]
  split_ifs with h
  · rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
      show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 by omega]; simp
  · rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd,
      show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl

private theorem cos_word (x d : Binary64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^
        ppSgn .cos (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat) : Binary64) =
      ExecFloat.Binary.toNatBits d := by
  show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^ 0#64).toNat) : Binary64) = _
  rw [xor_zero_eq]

/-- The word of the main path at `2|x| = n`, whatever the rest and the tiny path. -/
private theorem main_wordG (fn : PiFn) (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (tiny : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52) {n : ℤ} (hn : 2 * |val x| = n) :
    ExecFloat.Binary.toNatBits (ppFG fn (ppMainG fn rest) tiny x) =
      ((ppTab fn).getD (n % 4).toNat 0).toNat ^^^
        (if fn = .cos then 0 else ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63) := by
  obtain ⟨e, haf, hav, hlo, hhi⟩ := ppFG_main fn (ppMainG fn rest) tiny hx h1 h2
  rw [← hav] at hlo hhi hn
  rw [e, ppMainG_exact fn rest _ haf hlo hhi hn,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
    BitVec.toNat_xor]
  have hw := toNatBits_lt64 x
  cases fn with
  | cos => simp [ppSgn]
  | sin =>
    simp only [ppSgn, show (PiFn.sin = PiFn.cos) = False from by simp, ite_false]
    rw [F64.sp64_sign_mask _ hw]
    split_ifs with h
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 by omega]; simp
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl
  | tan =>
    simp only [ppSgn, show (PiFn.tan = PiFn.cos) = False from by simp, ite_false]
    rw [F64.sp64_sign_mask _ hw]
    split_ifs with h
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 by omega]; simp
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl

private theorem tiny_zero_word {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits (x * ExecFloat.Binary.ofNatBits wPI) =
      ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
  rcases eq_zero_word hx h0 with e | e <;> rw [e]
  · rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)]
    decide +kernel
  · rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)]
    decide +kernel

/-- The sign of `x` from its word, off zero. -/
private theorem sign_of_word {x : Binary64} (hx : Fin64 x) (h1 : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x) ∧ (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x < 0) := by
  obtain ⟨hlo, hpos, hneg⟩ := le_abs_of_word hx (T := 963) (by norm_num) (by omega)
  have h0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; linarith [two_zpow_pos (((963 : ℕ) : ℤ) - 1023)]
  exact ⟨fun h => lt_of_le_of_ne (hpos h) (Ne.symm h0), fun h => lt_of_le_of_ne (hneg h) h0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ppFG_sin_int (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (tiny : Binary64 → Binary64)
    (htz : ∀ x : Binary64, Fin64 x → val x = 0 → ExecFloat.Binary.toNatBits (tiny x) = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63) {x : Binary64} (hx : Fin64 x) {N : ℤ} (hN : val x = N) :
    ExecFloat.Binary.toNatBits (ppFG .sin (ppMainG .sin rest) tiny x) = zeroOf64 x := by
  unfold zeroOf64
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny .sin (ppMainG .sin rest) tiny hx ht
    rw [e]
    have : N = 0 := by
      rw [hN] at hs
      have : |(N : ℝ)| < 1 := lt_of_lt_of_le hs (by norm_num)
      have : |N| < 1 := by exact_mod_cast this
      rw [abs_lt] at this; omega
    exact htz x hx (by rw [hN, this]; simp)
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · rw [main_wordG .sin rest tiny hx (by omega) hm (n := 2 * |N|) (by rw [hN]; push_cast; ring)]
    have : (2 * |N|) % 4 = 0 ∨ (2 * |N|) % 4 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> simp [ppTab]
  · obtain ⟨e, -⟩ := ppFG_big .sin (ppMainG .sin rest) tiny hx (by omega)
    rw [e]
    show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat : Binary64) = _
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
      F64.sp64_sign_mask _ hw]
    split_ifs with h
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 by omega]; rfl
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl

private theorem ppF_sin_int (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ} (hN : val x = N) :
    ExecFloat.Binary.toNatBits (ppFT kt .sin x) = zeroOf64 x :=
  ppFG_sin_int (ppRestT kt .sin) (ppTiny .sin) (fun _ hx h0 => tiny_zero_word hx h0) hx hN

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ppFG_cos_half (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (tiny : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ}
    (hN : val x = N + 1 / 2) : ExecFloat.Binary.toNatBits (ppFG .cos (ppMainG .cos rest) tiny x) = 0 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hA : (1 : ℝ) / 2 ≤ |val x| := by
    rw [hN]
    rcases le_or_gt 0 N with h | h
    · have : (0 : ℝ) ≤ N := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (N : ℝ) ≤ -1 := by exact_mod_cast (by omega : N ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨-, hs⟩ := ppFG_tiny .cos (ppMainG .cos rest) tiny hx ht
    linarith [show (1 : ℝ) / 2 ^ 60 < 1 / 2 by norm_num]
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · rw [main_wordG .cos rest tiny hx (by omega) hm (n := |2 * N + 1|) (by
      rw [hN]; push_cast; rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring)]
    have : |2 * N + 1| % 4 = 1 ∨ |2 * N + 1| % 4 = 3 := by
      rcases abs_choice (2 * N + 1) with h | h <;> rw [h] <;> omega
    rcases this with h | h <;> rw [h] <;> simp [ppTab]
  · obtain ⟨-, hb⟩ := ppFG_big .cos (ppMainG .cos rest) tiny hx (by omega)
    obtain ⟨M, hM, -⟩ := big_int hx hb
    have : (M : ℝ) = N + 1 / 2 := by rw [← hM, hN]
    have h2 : ((2 * M : ℤ) : ℝ) = ((2 * N + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega

private theorem ppF_cos_half (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ}
    (hN : val x = N + 1 / 2) : ExecFloat.Binary.toNatBits (ppFT kt .cos x) = 0 :=
  ppFG_cos_half (ppRestT kt .cos) (ppTiny .cos) hx hN

private theorem xor64 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    a * 2 ^ 63 ^^^ b * 2 ^ 63 = (a + b) % 2 * 2 ^ 63 := by
  interval_cases a <;> interval_cases b <;> rfl

private theorem xor_inf64 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (0x7ff0000000000000 + a * 2 ^ 63) ^^^ b * 2 ^ 63 = 0x7ff0000000000000 + (a + b) % 2 * 2 ^ 63 := by
  interval_cases a <;> interval_cases b <;> rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ppFG_tan_int (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (tiny : Binary64 → Binary64)
    (htz : ∀ x : Binary64, Fin64 x → val x = 0 → ExecFloat.Binary.toNatBits (tiny x) = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63) {x : Binary64} (hx : Fin64 x) {N : ℤ} (hN : val x = N) :
    ExecFloat.Binary.toNatBits (ppFG .tan (ppMainG .tan rest) tiny x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + N.natAbs) % 2 * 2 ^ 63 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hs2 : ExecFloat.Binary.toNatBits x / 2 ^ 63 < 2 := by omega
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny .tan (ppMainG .tan rest) tiny hx ht
    rw [e]
    have : N = 0 := by
      rw [hN] at hs
      have : |(N : ℝ)| < 1 := lt_of_lt_of_le hs (by norm_num)
      have : |N| < 1 := by exact_mod_cast this
      rw [abs_lt] at this; omega
    rw [htz x hx (by rw [hN, this]; simp), this]
    simp; omega
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · rw [main_wordG .tan rest tiny hx (by omega) hm (n := 2 * |N|) (by rw [hN]; push_cast; ring)]
    simp only [show (PiFn.tan = PiFn.cos) = False from by simp, ite_false]
    have hab : |N| = (N.natAbs : ℤ) := Int.abs_eq_natAbs N
    rcases Nat.even_or_odd N.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h : (2 * |N|) % 4 = 0 := by omega
      rw [h]
      have := xor64 0 _ (by norm_num) hs2
      simp only [ppTab, Int.toNat_zero, List.getD_cons_zero] at this ⊢
      rw [show (0#64).toNat = 0 * 2 ^ 63 from rfl, this]; omega
    · have h : (2 * |N|) % 4 = 2 := by omega
      rw [h]
      have := xor64 1 _ (by norm_num) hs2
      simp only [ppTab]
      rw [show ([0#64, 0x7ff0000000000000#64, 0x8000000000000000#64, 0xfff0000000000000#64].getD
        (2 : ℤ).toNat 0).toNat = 1 * 2 ^ 63 from rfl, this]; omega
  · obtain ⟨e, hb⟩ := ppFG_big .tan (ppMainG .tan rest) tiny hx (by omega)
    obtain ⟨M, hM, hpar⟩ := big_int hx hb
    have hMN : M = N := by
      have : (M : ℝ) = N := by rw [← hM, hN]
      exact_mod_cast this
    rw [e]
    show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64) ^^^
        ppPar (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) <<< 63).toNat : Binary64) = _
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
      BitVec.toNat_xor, BitVec.toNat_shiftLeft, hpar, hMN]
    have hsm : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat =
        ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
      rw [F64.sp64_sign_mask _ hw]
      split_ifs with h
      · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 by omega]; rfl
      · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl
    rw [hsm, Nat.shiftLeft_eq]
    have hq : N.natAbs % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [Nat.mod_eq_of_lt (by omega : N.natAbs % 2 * 2 ^ 63 < 2 ^ 64), xor64 _ _ hs2 hq]
    omega

private theorem ppF_tan_int (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ} (hN : val x = N) :
    ExecFloat.Binary.toNatBits (ppFT kt .tan x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + N.natAbs) % 2 * 2 ^ 63 :=
  ppFG_tan_int (ppRestT kt .tan) (ppTiny .tan) (fun _ hx h0 => tiny_zero_word hx h0) hx hN

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem ppFG_tan_half (rest : BitVec 64 → BitVec 32 → Binary64 → Binary64)
    (tiny : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ}
    (hN : val x = N + 1 / 2) :
    ExecFloat.Binary.toNatBits (ppFG .tan (ppMainG .tan rest) tiny x) = 0x7ff0000000000000 + N.natAbs % 2 * 2 ^ 63 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hA : (1 : ℝ) / 2 ≤ |val x| := by
    rw [hN]
    rcases le_or_gt 0 N with h | h
    · have : (0 : ℝ) ≤ N := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (N : ℝ) ≤ -1 := by exact_mod_cast (by omega : N ≤ -1)
      rw [abs_of_neg (by linarith)]; linarith
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨-, hs⟩ := ppFG_tiny .tan (ppMainG .tan rest) tiny hx ht
    linarith [show (1 : ℝ) / 2 ^ 60 < 1 / 2 by norm_num]
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · rw [main_wordG .tan rest tiny hx (by omega) hm (n := |2 * N + 1|) (by
      rw [hN]; push_cast; rw [← abs_two, ← abs_mul, abs_two]; congr 1; ring)]
    simp only [show (PiFn.tan = PiFn.cos) = False from by simp, ite_false]
    obtain ⟨hpos, hneg⟩ := sign_of_word hx (by omega)
    have e1 : ([0#64, 0x7ff0000000000000#64, 0x8000000000000000#64, 0xfff0000000000000#64].getD
        (1 : ℤ).toNat 0).toNat = 0x7ff0000000000000 + 0 * 2 ^ 63 := rfl
    have e3 : ([0#64, 0x7ff0000000000000#64, 0x8000000000000000#64, 0xfff0000000000000#64].getD
        (3 : ℤ).toNat 0).toNat = 0x7ff0000000000000 + 1 * 2 ^ 63 := rfl
    simp only [ppTab]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hN0 : 0 ≤ N := by
        have := hpos hs; rw [hN] at this
        have : (-1 : ℝ) < N := by linarith
        have : (-1 : ℤ) < N := by exact_mod_cast this
        omega
      have hs0 : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 0 := by omega
      rw [hs0, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * N + 1)]
      rcases Nat.even_or_odd N.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show (2 * N + 1) % 4 = 1 by omega, e1, xor_inf64 0 0 (by norm_num) (by norm_num)]; omega
      · rw [show (2 * N + 1) % 4 = 3 by omega, e3, xor_inf64 1 0 (by norm_num) (by norm_num)]; omega
    · have hN0 : N < 0 := by
        have := hneg (by omega); rw [hN] at this
        have : (N : ℝ) < 0 := by linarith
        exact_mod_cast this
      have hs1 : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
      rw [hs1, abs_of_neg (by omega : 2 * N + 1 < 0)]
      rcases Nat.even_or_odd N.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show -(2 * N + 1) % 4 = 3 by omega, e3, xor_inf64 1 1 (by norm_num) (by norm_num)]; omega
      · rw [show -(2 * N + 1) % 4 = 1 by omega, e1, xor_inf64 0 1 (by norm_num) (by norm_num)]; omega
  · obtain ⟨-, hb⟩ := ppFG_big .tan (ppMainG .tan rest) tiny hx (by omega)
    obtain ⟨M, hM, -⟩ := big_int hx hb
    have : (M : ℝ) = N + 1 / 2 := by rw [← hM, hN]
    have h2 : ((2 * M : ℤ) : ℝ) = ((2 * N + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega

private theorem ppF_tan_half (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x) {N : ℤ}
    (hN : val x = N + 1 / 2) :
    ExecFloat.Binary.toNatBits (ppFT kt .tan x) = 0x7ff0000000000000 + N.natAbs % 2 * 2 ^ 63 :=
  ppFG_tan_half (ppRestT kt .tan) (ppTiny .tan) hx hN

/-! ## The promises -/

/-- **The binary64 `sinpi`, `cospi` and `tanpi` within `2^p` ulps**, on a kernel of the reduced
`t` that keeps the promise `PPKtOK`. -/
theorem ppFT_spec (fn : PiFn) {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : PPKtOK fn kt p) (hp : 0 ≤ p) : PiSpec64 fn (ppFT kt fn) (some p) := by
  cases fn with
  | sin =>
    exact ⟨fun x hx hn => ppF_acc .sin hk hp hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppF_sin_int kt hx hN, fun x hx => ppF_nan kt .sin hx⟩
  | cos =>
    exact ⟨fun x hx hn => ppF_acc .cos hk hp hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppF_cos_half kt hx hN, fun x hx => ppF_nan kt .cos hx⟩
  | tan =>
    exact ⟨fun x hx hn => ppF_acc .tan hk hp hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppF_tan_int kt hx hN, fun x hx _ hN => ppF_tan_half kt hx hN,
      fun x hx => ppF_nan kt .tan hx⟩

/-- **The binary64 `sinpi`, `cospi` and `tanpi` within `2^p` ulps**, on a kernel program `kerIR`
that keeps the promise `PPKerOK`. -/
theorem ppFnK_spec (fn : PiFn) {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hir : D1KerIR kerIR ker)
    (hk : PPKerOK fn ker p) (hp : 0 ≤ p) (name : String) :
    PiSpec64 fn (ppFnK kerIR fn name).run (some p) := by
  rw [funext (ppFnK_run hir fn name)]
  exact ppFT_spec fn (ppKt_ok hk) hp

/-- The faithful kernels keep their promise. -/
private theorem ppKer_ok {ws : List (BitVec 64)} (hk : C64KerPOK (c64FKP ws))
    (hd : D1KerOK (d1Ker ws) 0 (1 / 2 ^ 62)) (fn : PiFn) : PPKerOK fn (ppKer ws fn) 0 := by
  cases fn with
  | sin => exact ppKerOK_sin hd (by norm_num)
  | cos => exact ppKerOK_cos hd (by norm_num)
  | tan => exact ppKerOK_tan (tanKer_ok hk)

/-- **The faithful binary64 `sinpi`, `cospi` and `tanpi`**, on any table whose fast kernel keeps
its promise (`c64FKP_ok`). -/
theorem ppFn_spec {ws : List (BitVec 64)} (hk : C64KerPOK (c64FKP ws))
    (hd : D1KerOK (d1Ker ws) 0 (1 / 2 ^ 62)) (fn : PiFn) (name : String) :
    PiSpec64 fn (ppFn ws fn name).run (some 0) :=
  ppFnK_spec fn (fun i rh rl ρ => ppKerIR_eval ws fn i rh rl ρ) (ppKer_ok hk hd fn) le_rfl name

end Mathri.Pi
