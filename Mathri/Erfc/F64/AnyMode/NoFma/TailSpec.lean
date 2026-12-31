/-
`Mathri.Erfc.ntM` is within an ulp of `erfc x` on every finite `x` in the directed modes, and keeps the
promise behind `MATHRI_RM_ALT64` (`Mathri.Erfc.nt_alt64_spec`). No axiom.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.Tail
public import Mathri.Erfc.Spec
public import Mathri.Promise.AltHot
import Mathri.Erfc.F64.Alt
import Mathri.Erfc.F64.AnyMode.NoFma.TailRun
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.Fin
import Mathri.Erfc.F64.Range
import Mathri.Erfc.F64.CR.Spec
import Mathri.Erfc.F64.IN.Spec
import Mathri.Erfc.F64.P0.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg erf_zero erfc_pos)

set_option exponentiation.threshold 2000

/-! ## Constants -/

private theorem w_min : Fin64 (f64w 0x0010000000000000) ∧ val (f64w 0x0010000000000000) = 2 ^ (-1022 : ℤ) := by
  have h := val_ofNatBits_normal false 1 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1, h.2.trans ?_⟩
  norm_num

private theorem w_z : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact_mod_cast this

private theorem w_one : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

private theorem w_two : Fin64 (f64w wTwo) ∧ val (f64w wTwo) = 2 := by
  have := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  exact_mod_cast this

private theorem big4 : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem grid_pow (k : ℤ) (h : -1074 ≤ k) : OnGrid ((2 : ℝ) ^ k) := by
  simpa using onGrid_of_int 1 k (by norm_num) h

private theorem ulp_half {v : ℝ} (h : 1 / 2 ≤ v) : 1 / 2 ^ 53 ≤ ulp v := by
  have := ulp_ge_pow (v := v) (E := -1) (by rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  exact le_trans (by norm_num) this

private theorem ulp_one {v : ℝ} (h : 1 ≤ v) : 1 / 2 ^ 52 ≤ ulp v := by
  have := ulp_ge_pow (v := v) (E := 0) (by rw [abs_of_pos (by linarith only [h])]; simpa using h)
  exact le_trans (by norm_num) this

/-- `erf a ≤ 2^-53` below `2^-54`. -/
private theorem erf_tiny {a : ℝ} (h0 : 0 ≤ a) (ha : a < 1 / 2 ^ 54) : erf a ≤ 1 / 2 ^ 53 := by
  have h := FloatLib.Numerics.abs_erf_sub_erf_le a 0
  rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg h0] at h
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    have := Real.pi_gt_d4; norm_num at this ⊢; linarith only [this]
  have h2 : 2 / √Real.pi ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hpi]
  have h3 := le_trans (le_abs_self _) (h.trans (mul_le_mul_of_nonneg_right h2 h0))
  have e : (2 : ℝ) * (1 / 2 ^ 54) = 1 / 2 ^ 53 := by norm_num
  linarith only [h3, ha, e]

/-! ## `|x| < 2^-54` -/

private theorem tiny_fin {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < ntLo) :
    Fin64 (f64w wOne64) ∧ |val (f64w wOne64) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  obtain ⟨f1, v1⟩ := w_one
  have hlt : |val x| < 1 / 2 ^ 54 := by
    have := (word_cmp hx (c := ntLo) (by unfold ntLo; norm_num)).1 h
    rwa [show wordAbs ntLo = 1 / 2 ^ 54 by unfold wordAbs ntLo; norm_num] at this
  have bound : |erf (val x)| ≤ 1 / 2 ^ 53 := by
    have e := erf_tiny (abs_nonneg _) hlt
    rcases lt_trichotomy (val x) 0 with hn | hz | hp
    · rw [abs_of_neg hn, erf_neg] at e
      have he := FloatLib.Numerics.erf_pos (neg_pos.2 hn)
      rw [erf_neg] at he
      rwa [abs_of_neg (neg_pos.1 he)]
    · rw [hz, erf_zero, abs_zero]
      norm_num
    · rw [abs_of_pos hp] at e
      rwa [abs_of_pos (FloatLib.Numerics.erf_pos hp)]
  have ev : erfc (val x) = 1 - erf (val x) := rfl
  refine ⟨f1, le_trans ?_ (ulp_half (by rw [ev]; linarith only [(abs_le.1 bound).2]))⟩
  rwa [v1, ev, sub_sub_cancel]

/-- `2^-K·ulp V ≤ ulp (2^-K·V)`, for a normal `V`. -/
private theorem ulp_scale {V : ℝ} (hV : 1 / 2 ^ 11 ≤ V) (k : ℤ) (hk : 0 ≤ k) :
    ulp V * 2 ^ (-k) ≤ ulp (V * 2 ^ (-k)) := by
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  by_cases ht : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * 2 ^ (-k)|
  · rw [ulp_mul_two_zpow (-k) (by rw [abs_of_pos hV0]; exact le_trans (by norm_num) hV) ht]
  · push Not at ht
    rw [abs_of_pos (mul_pos hV0 (two_zpow_pos _))] at ht
    have hVk : |V| < 2 ^ (k - 1022) := by
      rw [abs_of_pos hV0]
      have : V = V * 2 ^ (-k) * 2 ^ k := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
      rw [this, show k - 1022 = -1022 + k by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_lt_mul_of_pos_right ht (two_zpow_pos _)
    have hk1 : 1 ≤ k := by
      by_contra hc
      have h1 : (1 : ℝ) ≤ 2 ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 11 := by norm_num
      have h3 := mul_le_mul_of_nonneg_left h1 hV0.le
      rw [mul_one] at h3
      exact absurd hV (not_le.2 (h3.trans_lt (ht.trans h2)))
    have hu := ulp_le_of_lt hV0.ne' (by omega) hVk
    have := mul_le_mul_of_nonneg_right hu (two_zpow_pos (-k)).le
    rw [← zpow_add₀ (by norm_num)] at this
    refine this.trans ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (ulp64_ge_min _))

/-- The integer `ntW`: `q`'s significand rounded at the bit `601 - E`. -/
private theorem ntW_toNat {qb : BitVec 64} {E F : ℕ} (hq : qb.toNat = E * 2 ^ 52 + F) (hF : F < 2 ^ 52)
    (hE : 539 ≤ E) (hE2 : E ≤ 600) :
    (ntW qb).toNat ≤ 2 ^ 52 ∧
      |((ntW qb).toNat : ℤ) * 2 ^ (601 - E) - (2 ^ 52 + F : ℕ)| ≤ 2 ^ (600 - E) ∧
      (E = 600 → (ntW qb).toNat = (2 ^ 52 + F) / 2 + (2 ^ 52 + F) % 2) := by
  set sig := 2 ^ 52 + F with hsig
  have esig : ((qb &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat = sig := by
    rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, Nat.or_comm,
      hq, show (E * 2 ^ 52 + F) % 2 ^ 52 = F by omega]
    have := Nat.two_pow_add_eq_or_of_lt (i := 52) (b := F) hF 1
    rw [Nat.mul_one] at this
    exact this.symm
  have esh : (qb >>> 52).toNat = E := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hq]; omega
  have es : (601#64 - (qb >>> 52)).toNat = 601 - E := by
    rw [BitVec.toNat_sub, esh, BitVec.toNat_ofNat]; omega
  have es1 : (601#64 - (qb >>> 52) - 1#64).toNat = 600 - E := by
    rw [BitVec.toNat_sub, es, BitVec.toNat_ofNat]; omega
  set a := sig / 2 ^ (600 - E) with ha
  have ea : sig / 2 ^ (601 - E) = a / 2 := by
    rw [ha, Nat.div_div_eq_div_mul, ← pow_succ, show 600 - E + 1 = 601 - E by omega]
  have hsigb : sig < 2 ^ 53 := by rw [hsig]; omega
  have hab : a ≤ sig := Nat.div_le_self _ _
  have hn : (ntW qb).toNat = a / 2 + a % 2 := by
    unfold ntW
    dsimp only
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, es, es1,
      esig, Nat.mod_eq_of_lt (show 601 - E < 64 by omega), Nat.mod_eq_of_lt (show 600 - E < 64 by omega),
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ea, ← ha,
      show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, pow_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hs52 : 2 ^ 52 ≤ sig := by rw [hsig]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]
    rcases eq_or_lt_of_le hE2 with h | h
    · have e : a = sig := by rw [ha, h]; simp
      omega
    · have : a ≤ sig / 2 := by
        rw [ha]; exact Nat.div_le_div_left (Nat.le_self_pow (by omega) 2) (by norm_num)
      omega
  · have hdm := Nat.div_add_mod sig (2 ^ (600 - E))
    rw [← ha] at hdm
    have hr := Nat.mod_lt sig (show 0 < 2 ^ (600 - E) by positivity)
    have e2 : (2 : ℤ) ^ (601 - E) = 2 * 2 ^ (600 - E) := by
      rw [show 601 - E = (600 - E) + 1 by omega, pow_succ]; ring
    have h2 : 2 * (a / 2 + a % 2) = a ∨ 2 * (a / 2 + a % 2) = a + 1 := by omega
    rw [hn, e2]
    have hdm' : (2 : ℤ) ^ (600 - E) * a + (sig % 2 ^ (600 - E) : ℕ) = sig := by exact_mod_cast hdm
    have hr' : ((sig % 2 ^ (600 - E) : ℕ) : ℤ) < 2 ^ (600 - E) := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ (sig % 2 ^ (600 - E) : ℕ) := Int.natCast_nonneg _
    have key : ((a / 2 + a % 2 : ℕ) : ℤ) * (2 * 2 ^ (600 - E)) =
        (2 * (a / 2 + a % 2) : ℕ) * 2 ^ (600 - E) := by push_cast; ring
    rw [key, abs_le]
    rcases h2 with h | h <;> rw [h]
    · rw [mul_comm] at hdm'; constructor <;> linarith only [hdm', hr', hr0]
    · rw [mul_comm] at hdm'; push_cast at hdm' hr' hr0 ⊢; constructor <;> linarith only [hdm', hr', hr0]
  · intro h
    have e : a = sig := by rw [ha, h]; simp
    rw [hn, e]

/-- A positive normal `q`, from its word. -/
private theorem q_word {q : Binary64} (fq : Fin64 q) (h : (2 : ℝ) ^ (-484 : ℤ) ≤ val q) :
    ∃ E F : ℕ, (bits64 q).toNat = E * 2 ^ 52 + F ∧ F < 2 ^ 52 ∧ 539 ≤ E ∧
      val q = (2 ^ 52 + F : ℕ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  have hpos : 0 < val q := (two_zpow_pos _).trans_le h
  have hW := toNatBits_lt64 q
  have hlt : ExecFloat.Binary.toNatBits q < 2 ^ 63 := by
    by_contra c
    exact absurd ((val_word_sign q fq).2.1 (not_lt.1 c)) (not_le.2 hpos)
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits q % 2 ^ 63 := by
    by_contra c
    push Not at c
    have := (word_cmp fq (c := 2 ^ 52) (by norm_num)).1 c
    rw [abs_of_pos hpos, show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num] at this
    exact absurd (h.trans_lt this) (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have v := val_word fq h52
  rw [ite_eq_left hlt, one_mul, Nat.mod_eq_of_lt hlt] at v
  rw [Nat.mod_eq_of_lt hlt] at h52
  set W := ExecFloat.Binary.toNatBits q with hWd
  refine ⟨W / 2 ^ 52, W % 2 ^ 52, by rw [sp64_bits, ← hWd]; omega, Nat.mod_lt _ (by norm_num), ?_, v⟩
  have b := (wordAbs_bounds W).2
  rw [← v] at b
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt b)
  omega

/-- **The last step**: `q = r·2^(600-K)`, `r` faithful to `V`. -/
private theorem ntFin_ok (m : Mode) {q : Binary64} (fq : Fin64 q) {r V : ℝ} {K : ℕ} (hK : K ≤ 1072)
    (vq : val q = r * 2 ^ (600 - (K : ℤ))) (hr1 : 1 / 2 ^ 12 ≤ r) (hr2 : r ≤ 4)
    (hV : 1 / 2 ^ 11 ≤ V) (hV3 : V ≤ 3) (er : |r - V| ≤ ulp V) :
    Fin64 (ntFin m q) ∧ |val (ntFin m q) - V * 2 ^ (-(K : ℤ))| ≤ ulp (V * 2 ^ (-(K : ℤ))) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr1
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have pK := two_zpow_pos (-(K : ℤ))
  have p600 := two_zpow_pos (600 - (K : ℤ))
  obtain ⟨fm, vm⟩ : Fin64 (f64w wM600) ∧ val (f64w wM600) = 2 ^ (-600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wM600) (q := 1 / 2 ^ 600) (by decide +kernel)
    exact ⟨f, by rw [v]; push_cast; norm_num⟩
  have ql : (2 : ℝ) ^ (-484 : ℤ) ≤ val q := by
    rw [vq]
    have h1 : (2 : ℝ) ^ (-472 : ℤ) ≤ 2 ^ (600 - (K : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 12 * 2 ^ (-472 : ℤ) := by norm_num
    rw [e]; exact mul_le_mul hr1 h1 (two_zpow_pos _).le hr0.le
  -- the result before the rounding
  have er' : val q * 2 ^ (-600 : ℤ) = r * 2 ^ (-(K : ℤ)) := by
    rw [vq, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  set v := V * 2 ^ (-(K : ℤ)) with hv
  have hv0 : 0 < v := mul_pos hV0 pK
  have close : |r * 2 ^ (-(K : ℤ)) - v| ≤ ulp V * 2 ^ (-(K : ℤ)) := by
    rw [hv, ← sub_mul, abs_mul, abs_of_pos pK]; exact mul_le_mul_of_nonneg_right er pK.le
  have closev : |r * 2 ^ (-(K : ℤ)) - v| ≤ ulp v := close.trans (ulp_scale hV _ (by omega))
  obtain ⟨E, F, hb, hF, hE, vqE⟩ := q_word fq ql
  unfold ntFin
  by_cases hc : (bits64 q).toNat < ntSub
  swap
  · rw [ite_eq_right hc]
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q * 2 ^ (-600 : ℤ) := by
      have hE6 : 601 ≤ E := by unfold ntSub at hc; omega
      have h1 : (2 : ℝ) ^ (-422 : ℤ) ≤ val q := by
        rw [vqE]
        have h2 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + F : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
        have h3 : (2 : ℝ) ^ (-474 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (-422 : ℤ) = 2 ^ 52 * 2 ^ (-474 : ℤ) := by norm_num
        rw [e]; exact mul_le_mul h2 h3 (two_zpow_pos _).le (by positivity)
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-422 : ℤ) * 2 ^ (-600 : ℤ) := by
        rw [← zpow_add₀ (by norm_num)]; norm_num
      rw [e]; exact mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le
    have g : OnGrid (val q * 2 ^ (-600 : ℤ)) := by
      have q0 : 0 < val q := (two_zpow_pos _).trans_le ql
      refine onGrid_scale (onGrid_val fq) _ ?_ ?_
      · rw [abs_of_pos q0]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ql
      · rwa [abs_of_pos (mul_pos q0 (two_zpow_pos _))]
    obtain ⟨f, w⟩ := mulM_exact m fq fm (by
      rw [vm, er', abs_of_pos (mul_pos hr0 pK)]
      have : (2 : ℝ) ^ (-(K : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      exact (mul_le_mul hr2 this pK.le (by norm_num)).trans (by rw [mul_one]; exact big4))
      (by rw [vm]; exact g)
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.mul q (f64w wM600) m) - v| ≤ _
    rw [w, vm, er']; exact closev
  rw [ite_eq_left hc]
  have hE6 : E ≤ 600 := by unfold ntSub at hc; omega
  obtain ⟨n52, nerr, n600⟩ := ntW_toNat hb hF hE hE6
  set n := (ntW (bits64 q)).toNat with hn
  obtain ⟨fy, vy⟩ : Fin64 (f64w n) ∧ val (f64w n) = n * (2 : ℝ) ^ (-1074 : ℤ) := by
    have h := val_ofNatBits_grid false 0 n (by omega) (by norm_num) (.inl rfl)
    have e : (if false = true then 2 ^ 63 else 0) + 0 * 2 ^ 52 + n = n := by simp
    rw [e] at h
    exact ⟨h.1, h.2.trans (by simp)⟩
  obtain ⟨ft, vt⟩ := w_min
  obtain ⟨fz, vz⟩ := w_z
  have p := two_zpow_pos (-1022)
  have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  obtain ⟨ftt, -⟩ := mulM_spec m ft ft (by
    rw [vt, abs_of_pos (mul_pos p p)]
    exact (mul_le_mul p1 p1 p.le zero_le_one).trans (by rw [mul_one]; linarith only [big4]))
  obtain ⟨f0, v0⟩ := mulM_exact m fz ftt (by rw [vz, zero_mul, abs_zero]; positivity)
    (by rw [vz, zero_mul]; exact onGrid_zero)
  rw [vz, zero_mul] at v0
  have nb : (n : ℝ) * 2 ^ (-1074 : ℤ) ≤ 1 := by
    have h1 : (n : ℝ) ≤ 2 ^ 52 := by exact_mod_cast n52
    exact (mul_le_mul_of_nonneg_right h1 (two_zpow_pos _).le).trans (by norm_num)
  obtain ⟨fs, vs⟩ := addM_exact m fy f0 (by
    rw [vy, v0, add_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos _).le)]
    linarith only [nb, big4]) (by
    rw [vy, v0, add_zero]
    have := onGrid_of_int_le (n : ℤ) (-1074) (by rw [Nat.abs_cast]; exact_mod_cast (by omega : n ≤ 2 ^ 53))
      (by norm_num)
    rwa [Int.cast_natCast] at this)
  rw [v0, add_zero, vy] at vs
  refine ⟨fs, ?_⟩
  change |val (ExecFloat.Binary.add (f64w n) (ExecFloat.Binary.mul (f64w 0) (ExecFloat.Binary.mul
    (f64w 0x0010000000000000) (f64w 0x0010000000000000) m) m) m) - v| ≤ _
  rw [vs]
  -- half a unit of the subnormal grid
  set r' := r * 2 ^ (-(K : ℤ)) with hr'
  have er'' : r' = (2 ^ 52 + F : ℕ) * (2 : ℝ) ^ ((E : ℤ) - 1675) := by
    rw [← er', vqE, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have half : |(n : ℝ) * 2 ^ (-1074 : ℤ) - r'| ≤ 2 ^ (-1075 : ℤ) := by
    have e1 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (601 - E) * 2 ^ ((E : ℤ) - 1675) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have e2 : (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (600 - E) * 2 ^ ((E : ℤ) - 1675) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [e1, e2, er'', ← mul_assoc, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (two_zpow_pos _).le
    have := (Int.cast_le (R := ℝ)).2 nerr
    push_cast at this ⊢; exact this
  have umin := ulp64_ge_min v
  have h74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) := by
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  by_cases hvn : v < 2 ^ (-1022 : ℤ)
  · have hVk : |V| < 2 ^ ((K : ℤ) - 1022) := by
      rw [abs_of_pos hV0]
      have : V = v * 2 ^ (K : ℤ) := by rw [hv, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel,
        zpow_zero, mul_one]
      rw [this, show (K : ℤ) - 1022 = -1022 + K by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_lt_mul_of_pos_right hvn (two_zpow_pos _)
    have hK1 : 1 ≤ K := by
      by_contra c
      have e : K = 0 := by omega
      rw [hv, e] at hvn
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at hvn
      exact absurd hV (not_le.2 (hvn.trans (by norm_num)))
    have hu := ulp_le_of_lt hV0.ne' (by omega) hVk
    have c2 : |r' - v| ≤ 2 ^ (-1075 : ℤ) := by
      refine close.trans ((mul_le_mul_of_nonneg_right hu pK.le).trans (le_of_eq ?_))
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    have := abs_sub_le ((n : ℝ) * 2 ^ (-1074 : ℤ)) r' v
    linarith only [this, half, c2, umin, h74]
  push Not at hvn
  have rlt : r' < 2 ^ (-1022 : ℤ) := by
    have q1 : val q < 2 ^ (-422 : ℤ) := by
      rw [vqE]
      have h1 : ((2 ^ 52 + F : ℕ) : ℝ) < 2 ^ 53 := by exact_mod_cast (by omega : 2 ^ 52 + F < 2 ^ 53)
      have h2 : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-475 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e : (2 : ℝ) ^ (-422 : ℤ) = 2 ^ 53 * 2 ^ (-475 : ℤ) := by norm_num
      rw [e]; exact mul_lt_mul h1 h2 (two_zpow_pos _) (by positivity)
    have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-422 : ℤ) * 2 ^ (-600 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [← er', e]; exact mul_lt_mul_of_pos_right q1 (two_zpow_pos _)
  have c40 : |r' - v| ≤ v / 2 ^ 40 := by
    have hu : ulp V ≤ 1 / 2 ^ 51 := by
      have := ulp_le_of_lt hV0.ne' (E := 2) (by norm_num) (by rw [abs_of_pos hV0]; linarith only [hV3])
      rwa [show (2 : ℝ) ^ ((2 : ℤ) - 53) = 1 / 2 ^ 51 by norm_num] at this
    refine close.trans ?_
    have h1 : ulp V ≤ V / 2 ^ 40 := by
      refine hu.trans ?_
      have : (1 : ℝ) / 2 ^ 51 = (1 / 2 ^ 11) / 2 ^ 40 := by norm_num
      rw [this]; exact div_le_div_of_nonneg_right hV (by norm_num)
    exact (mul_le_mul_of_nonneg_right h1 pK.le).trans (le_of_eq (by rw [hv]; ring))
  have vlt : v < 2 ^ (-1021 : ℤ) := by
    have e : (2 : ℝ) ^ (-1021 : ℤ) = 2 * 2 ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have h1 := (abs_le.1 c40).1
    have h2 : v / 2 ^ 40 ≤ v / 4 := div_le_div_of_nonneg_left hv0.le (by norm_num) (by norm_num)
    linarith only [h1, h2, rlt, e, two_zpow_pos (-1022)]
  have uv : ulp v ≤ 2 ^ (-1074 : ℤ) := by
    have := ulp_le_of_lt hv0.ne' (E := -1021) (by norm_num) (by rwa [abs_of_pos hv0])
    rwa [show (-1021 : ℤ) - 53 = -1074 by norm_num] at this
  have c3 : |r' - v| ≤ 2 ^ (-1074 : ℤ) := closev.trans uv
  -- so `r'` is in the last binade below `2^-1022`
  have h1022 : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by norm_num
  have E600 : E = 600 := by
    by_contra c
    have h1 : ((2 ^ 52 + F : ℕ) : ℝ) < 2 ^ 53 := by exact_mod_cast (by omega : 2 ^ 52 + F < 2 ^ 53)
    have h2 : (2 : ℝ) ^ ((E : ℤ) - 1675) ≤ 2 ^ (-1076 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : r' < 2 ^ 53 * 2 ^ (-1076 : ℤ) := by
      rw [er'']; exact mul_lt_mul h1 h2 (two_zpow_pos _) (by positivity)
    have h4 := h3.trans_eq (show (2 : ℝ) ^ 53 * 2 ^ (-1076 : ℤ) = 2 ^ (-1022 : ℤ) / 2 by norm_num)
    have e2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1022 : ℤ) / 4 := by norm_num
    have h5 := (abs_le.1 c3).1
    have p := two_zpow_pos (-1022)
    generalize (2 : ℝ) ^ (-1074 : ℤ) = a at e2 h5
    generalize (2 : ℝ) ^ (-1022 : ℤ) = b at e2 h4 hvn p
    linarith only [h5, h4, e2, hvn, p]
  have er3 : r' = (2 ^ 52 + F : ℕ) * (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [er'', E600]; norm_num
  have low : 2 ^ 53 - 2 ≤ 2 ^ 52 + F := by
    have h1 := (abs_le.1 c3).1
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by rw [h74]; ring
    have h3 : ((2 ^ 53 - 2 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ) ≤ ((2 ^ 52 + F : ℕ) : ℝ) * 2 ^ (-1075 : ℤ) := by
      rw [← er3, show ((2 ^ 53 - 2 : ℕ) : ℝ) = 2 ^ 53 - 2 by norm_num, sub_mul, ← h1022, ← h2]
      linarith only [h1, hvn]
    exact_mod_cast le_of_mul_le_mul_right h3 (two_zpow_pos _)
  have nv := n600 E600
  have h2c : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by rw [h74]; ring
  rcases (show 2 ^ 52 + F = 2 ^ 53 - 2 ∨ 2 ^ 52 + F = 2 ^ 53 - 1 by omega) with e | e
  · have en : n = 2 ^ 52 - 1 := by rw [nv, e]; norm_num
    have ey : (n : ℝ) * 2 ^ (-1074 : ℤ) = r' := by rw [er3, e, en, h2c, show ((2 ^ 53 - 2 : ℕ) : ℝ) = 2 * ((2 ^ 52 - 1 : ℕ) : ℝ) by norm_num]; ring
    rw [ey]; exact closev
  · have en : n = 2 ^ 52 := by rw [nv, e]; norm_num
    have ey : (n : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) := by rw [en]; norm_num
    have ey2 : r' = 2 ^ (-1022 : ℤ) - 2 ^ (-1075 : ℤ) := by
      rw [er3, e, show ((2 ^ 53 - 1 : ℕ) : ℝ) = 2 ^ 53 - 1 by norm_num, sub_mul, one_mul, ← h1022]
    have h1 := (abs_le.1 c3).1
    rw [ey, abs_le]
    have q := two_zpow_pos (-1075)
    constructor <;> linarith only [h1, hvn, ey2, umin, h74, q]

/-- **`26 ≤ x < 27.25`**. -/
private theorem sub_fin' {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : wAlt ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wZero) :
    Fin64 (ntSubM m x) ∧ |val (ntSubM m x) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hA
  have eA : absW x = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [sp64_absW, BitVec.toNat_ofNat]; omega)
  obtain ⟨fS, fL, hS1, hS2, hL, -, hK, V, hV1, hV3, hSL, hVe⟩ :=
    c64BigM_spec m fx hA.symm hpos (le_trans (by unfold w716 wAlt; norm_num) h1) h2
  have hx2 : val x < 109 / 4 := by
    have := (word_cmp fx (c := wZero) (by unfold wZero; norm_num)).1 h2
    rw [show wordAbs wZero = 109 / 4 by unfold wordAbs wZero; norm_num] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hx0 : 0 ≤ val x := (val_word_sign x fx).1 hpos
  unfold ntSubM
  dsimp only
  rw [eA]
  set B := c64BigM m Mathri.Erfc.F64.Data.words x (BitVec.ofNat 64 A)
  set K := (B.1 >>> 8).toNat with hKd
  set S := B.2.1
  set L := B.2.2
  have hK' : K ≤ 1072 := by
    have hl := Real.log_two_gt_d9
    have hxx : val x ^ 2 ≤ (109 / 4) ^ 2 := pow_le_pow_left₀ hx0 hx2.le 2
    have h3 := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) K)
    have h4 : (K : ℝ) * (6931471803 / 10 ^ 10) ≤ (109 / 4) ^ 2 + 3 / 1000 := by
      have e : (6931471803 / 10 ^ 10 : ℝ) = 0.6931471803 := by norm_num
      rw [e]; linarith only [h3, hK, hxx]
    have h5 : (K : ℝ) < 1073 := by
      by_contra c
      push Not at c
      have := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 6931471803 / 10 ^ 10 by norm_num)
      exact absurd (this.trans h4) (by norm_num)
    have : K < 1073 := by exact_mod_cast h5
    omega
  have hS0 : 0 < val S := lt_of_lt_of_le (by norm_num) hS1
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV1
  obtain ⟨fr, er⟩ := fixDD_faithful hm fS fL
    (by rw [abs_of_pos hS0]; exact le_trans (by norm_num) hS1)
    (by rw [abs_of_pos hS0]; exact hS2.trans (by norm_num)) hL
    (v := V) (by rw [abs_of_pos hV0]; exact le_trans (by norm_num) hV1)
    (by
      rw [abs_of_pos hV0]
      exact hSL.trans (mul_le_mul_of_nonneg_right (by norm_num) hV0.le))
  have e1 : Mathri.Erf.e64Fin true m S L = fixDD m S L := rfl
  rw [e1]
  set r := fixDD m S L
  have hu : ulp V ≤ 1 / 2 ^ 51 := by
    have := ulp_le_of_lt hV0.ne' (E := 2) (by norm_num) (by rw [abs_of_pos hV0]; linarith only [hV3])
    rwa [show (2 : ℝ) ^ ((2 : ℤ) - 53) = 1 / 2 ^ 51 by norm_num] at this
  have hr1 : 1 / 2 ^ 12 ≤ val r := by have := (abs_le.1 er).1; linarith only [this, hu, hV1]
  have hr2 : val r ≤ 4 := by have := (abs_le.1 er).2; linarith only [this, hu, hV3]
  have hr0 : 0 < val r := lt_of_lt_of_le (by norm_num) hr1
  obtain ⟨fp, vp⟩ := pw_spec (K := B.1 >>> 8) (by omega)
  rw [← hKd] at vp
  have p600 := two_zpow_pos (600 - (K : ℤ))
  have hp1 : (2 : ℝ) ^ (-600 : ℤ) ≤ 2 ^ (600 - (K : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℝ) ^ (600 - (K : ℤ)) ≤ 2 ^ (600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hprod : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r * 2 ^ (600 - (K : ℤ))| := by
    rw [abs_mul, abs_of_pos hr0, abs_of_pos p600]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 * 2 ^ (-600 : ℤ) := by norm_num
    exact this.trans (mul_le_mul hr1 hp1 (two_zpow_pos _).le hr0.le)
  obtain ⟨fq, vq⟩ := mulM_exact m fr fp (by
      rw [vp, abs_of_pos (mul_pos hr0 p600)]
      exact (mul_le_mul hr2 hp2 p600.le (by norm_num)).trans (by norm_num))
    (by rw [vp]; exact onGrid_scale (onGrid_val fr) _ (by
      rw [abs_of_pos hr0]; exact le_trans (by norm_num) hr1) hprod)
  rw [vp] at vq
  have := ntFin_ok m fq hK' vq hr1 hr2 hV1 hV3 er
  rw [hVe] at this
  exact this

/-! ## Every finite input -/

/-- **`ntM` is faithful** on every finite input, in the directed modes. -/
theorem nt_fin {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (ntM m x) ∧ |val (ntM m x) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  have hax : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  have hw : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hs := val_word_sign x hx
  unfold ntM
  rw [hax, hw]
  split_ifs with h1 h2 h3 h4
  · exact tiny_fin hx h1
  · exact c64F_fin true (Or.inr ⟨rfl, hm⟩) hx (fun _ => h2)
  · exact sub_fin' hm hx (by omega) (not_lt.1 h2) h4
  · have hv : 109 / 4 ≤ val x := by
      have := word_ge hx (c := wZero) (by unfold wZero; norm_num) h4
      rw [show wordAbs wZero = 109 / 4 by unfold wordAbs wZero; norm_num,
        abs_of_nonneg (hs.1 (by omega))] at this
      exact this
    obtain ⟨ft, vt⟩ := w_min
    have p := two_zpow_pos (-1022)
    have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have pp : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (-1022 : ℤ) ≤ 2 ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, w⟩ := mulM_spec m ft ft (by
      rw [vt, abs_of_pos (mul_pos p p)]
      exact (mul_le_mul p1 p1 p.le zero_le_one).trans (by rw [mul_one]; linarith only [big4]))
    rw [vt] at w
    have b := roundAtM_between m onGrid_zero (grid_pow (-1074) le_rfl) (mul_pos p p).le pp
    rw [← w] at b
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.mul (f64w 0x0010000000000000) (f64w 0x0010000000000000) m) - _| ≤ _
    have h5 := erfc_lt1075 hv
    have h6 := erfc_pos (val x)
    have h7 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ (ulp64_ge_min _)
    rw [abs_le]
    constructor <;> linarith only [b.1, b.2, h5, h6, h7]
  · have hv : val x ≤ -(95 / 16) := by
      have := word_ge hx (c := wAlt) (by unfold wAlt; norm_num) h2
      rw [show wordAbs wAlt = 26 by unfold wordAbs wAlt; norm_num,
        abs_of_nonpos (hs.2.1 (by omega))] at this
      linarith only [this]
    obtain ⟨f2, v2⟩ := w_two
    refine ⟨f2, ?_⟩
    obtain ⟨c1, c2⟩ : 2 - 1 / 2 ^ 53 < erfc (val x) ∧ erfc (val x) < 2 := by
      have := erfc_cell_two hv
      rwa [show nBelow2 = 0x7fffffffffffffff from rfl, g54_below2.1, g54_below2.2] at this
    refine le_trans ?_ (ulp_one (v := erfc (val x)) (by
      linarith only [c1, show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num]))
    have e : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 52 := by norm_num
    rw [v2, abs_le]
    constructor <;> linarith only [c1, c2, e]

theorem nt_zero {m : Mode} {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ntM m x = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 := by
  rw [ntM, ite_eq_left (show (absW x).toNat < ntLo by rw [sp64_absW, sp64_zero hx h0]; decide)]
  rfl

/-- What a program of round-to-nearest and `ntM` in the directed modes do together. -/
private theorem nt_mix_spec {f : Fn1D} {p : ℤ} (hf : ErfcSpec64 f.run p) (hp : 0 ≤ p) {m : Mode}
    (hd : m = .down ∨ m = .up ∨ m = .towardZero) :
    ErfcSpec64 (fun x => if alt64Cond 0x7ff0000000000000#64 x then ntM m x else f.run x) p := by
  have cond : ∀ x : Binary64, alt64Cond 0x7ff0000000000000#64 x ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := fun x => by
    unfold alt64Cond
    rw [word64_abs_toNat]; rfl
  have hin : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 →
      (if alt64Cond 0x7ff0000000000000#64 x then ntM m x else f.run x) = ntM m x := fun x hx =>
    ite_eq_left ((cond x).2 hx)
  have hout : ∀ x, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 →
      (if alt64Cond 0x7ff0000000000000#64 x then ntM m x else f.run x) = f.run x := fun x hx =>
    ite_eq_right fun h => hx ((cond x).1 h)
  obtain ⟨hfin, hnan, hinf, hninf, -⟩ := hf
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩ <;> beta_reduce
  · rw [hin x (by have := sp64_fin_lt hx; omega)]
    obtain ⟨a, b⟩ := nt_fin hd hx
    refine ⟨a, b.trans (le_mul_of_one_le_left ((two_zpow_pos _).trans_le (ulp64_ge_min _)).le (one_le_zpow₀ (by norm_num) hp))⟩
  · have := sp64_nan_word hx
    rw [hout x (by omega)]; exact hnan x hx
  · rw [hout _ (by rw [sp64_inf_val]; norm_num)]; exact hinf
  · rw [hout _ (by rw [sp64_ninf_val]; norm_num)]; exact hninf
  · rw [hin x (by rw [sp64_zero hx h0]; norm_num)]; exact nt_zero hx h0

/-- The middle range uses the promise of `g`, both ends that of `ntM`. -/
theorem nt_alt64_spec {f g : Fn1D} {p : ℤ} (hf : ErfcSpec64 f.run p) (hp : 0 ≤ p) (name : String)
    {m : Mode} (hm : m.InC) (hg : ErfcSpec64 (f.runAlt64 g (BitVec.ofNat 64 wAlt) m) p) :
    ErfcSpec64 (f.runAlt64 (ntFn g name) 0x7ff0000000000000#64 m) p := by
  by_cases hn : m = .nearest
  · have : f.runAlt64 (ntFn g name) 0x7ff0000000000000#64 m = f.run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => absurd hn h.1)]
    rw [this]; exact hf
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := hm.resolve_left hn
  refine spec_or hg (nt_mix_spec hf hp hd) fun x => ?_
  unfold Fn1D.runAlt64
  simp only [ne_eq, hn, not_false_eq_true, true_and, ntFn_runM]
  by_cases hb : ntLo ≤ (absW x).toNat ∧ (absW x).toNat < wAlt
  · have h : alt64Cond (BitVec.ofNat 64 wAlt) x := hb.2
    have hf : alt64Cond 0x7ff0000000000000#64 x := lt_of_lt_of_le h (by decide)
    left
    rw [ite_eq_left hb, ite_eq_left hf, ite_eq_left h]
  · right; rw [ite_eq_right hb]

end Mathri.Erfc
