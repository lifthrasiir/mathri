/-
The small path of the accurate path of the binary64 `erf_cr` (`Mathri.Erf.eaSmall`), on the word
`w` of `x` with `0 < |x| < 1/16`, `|x| = M·2^(K - 1075)`:

* `eaSmallV_err`: `V = eaV C w` is within `15/4·M` of `y = erf |x|·2^(1202 - K)`, and
  `1.12·M·2^127 ≤ y ≤ 1.13·M·2^127`, given the data check `EASmallOK C`;
* `eaSmall_spec`: a nonzero result `n` is the cell of `erf |x|`, `g54 n < erf |x| < g54 (n + 1)`;
* `eaSmall_ne`: the result is nonzero when `erf |x|` is farther than `erf |x|/2^119` from the grid.

`T = l64Hor false U C` is Horner's scheme (`Mathri.Log2.l64Hor_spec`) on `U ≈ |x|²·2^128` for the
polynomial `Σ C_k·(-t)^k/2^127 ≈ erf(a)/a` (`eaQs`), which `abs_sub_erf_div_leK` bounds against
`erf(a)/a`.
-/
module

public import Mathri.Erf.F64.CR.AccCell
public import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Real

open FloatLib.Numerics


/-- `erfSmallErr` with the centre of the enclosure of `2/√π` a multiple of `2^-k`. -/
def erfSmallErrK (k : ℕ) (qs : List ℚ) (W : ℚ) (N n m : ℕ) : ℚ :=
  let K := enclMidK k (erfK0Encl n)
  pbnd (padd qs (psmul (-K.1) (erfT N))) 0 (W / m) m + K.2 * pabs (erfT N) W +
    (|K.1| + K.2) * (W ^ N / (N.factorial * (2 * N + 1)))

/-- **The small path's bound**: `erf a / a` from the polynomial `qs` in `a²`, for `a² ≤ W`. -/
theorem abs_sub_erf_div_leK (k : ℕ) {qs : List ℚ} {W : ℚ} {N n m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : 0 < a) (hW : a ^ 2 ≤ W) : |pv qs (a ^ 2) - erf a / a| ≤ erfSmallErrK k qs W N n m := by
  set K := enclMidK k (erfK0Encl n) with hK
  set T := erfT N with hT
  set c := 2 / √Real.pi with hc
  set G := (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a with hG
  have hK1 : |c - K.1| ≤ K.2 := abs_sub_enclMidK k (erfK0Encl_contains n)
  have hkb : |c| ≤ |K.1| + K.2 := by
    have := abs_sub_abs_le_abs_sub c K.1; push_cast at this ⊢; linarith only [this, hK1]
  have hser := erf_div_series ha N
  have hw0 : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
  have hW0 : (0 : ℝ) ≤ W := hw0.trans hW
  have herf : erf a / a = c * G := by unfold erf; rw [hG, hc]; ring
  have hD : pv (padd qs (psmul (-K.1) T)) (a ^ 2) = pv qs (a ^ 2) - K.1 * pv T (a ^ 2) := by
    rw [pv_padd, pv_psmul]; push_cast; ring
  have hpb : |pv (padd qs (psmul (-K.1) T)) (a ^ 2)| ≤
      pbnd (padd qs (psmul (-K.1) T)) 0 (W / m) m := by
    have hw : (0 : ℚ) ≤ W / m := by
      have : (0 : ℚ) ≤ W := by exact_mod_cast hW0
      positivity
    refine abs_pv_le_pbnd _ hw m 0 (by push_cast; exact hw0) ?_
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast; field_simp; linarith only [hW]
  have hTb : |pv T (a ^ 2)| ≤ pabs T W := abs_pv_le (by rw [abs_of_nonneg hw0]; exact hW) T
  have hR : a ^ (2 * N) / (N.factorial * (2 * N + 1)) ≤
      (W : ℝ) ^ N / (N.factorial * (2 * N + 1)) := by
    rw [pow_mul]; gcongr
  rw [herf]
  have hsplit : pv qs (a ^ 2) - c * G = pv (padd qs (psmul (-K.1) T)) (a ^ 2) +
      (K.1 - c) * pv T (a ^ 2) + c * (pv T (a ^ 2) - G) := by rw [hD]; ring
  rw [hsplit]
  simp only [erfSmallErrK]
  push_cast
  have t2 : |((K.1 : ℝ) - c) * pv T (a ^ 2)| ≤ K.2 * pabs T W := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hK1 hTb (abs_nonneg _) ((abs_nonneg _).trans hK1)
  have t3 : |c * (pv T (a ^ 2) - G)| ≤ (|K.1| + K.2) * (W ^ N / (N.factorial * (2 * N + 1))) := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hkb (hser.trans hR) (abs_nonneg _) ((abs_nonneg _).trans hkb)
  push_cast at t2 t3 hpb
  calc _ ≤ |pv (padd qs (psmul (-K.1) T)) (a ^ 2)| + |((K.1 : ℝ) - c) * pv T (a ^ 2)| +
        |c * (pv T (a ^ 2) - G)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by linarith only [hpb, t2, t3]

end Mathri.Real

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Numerics FloatLib.Floats Mathri.Log2

set_option exponentiation.threshold 2000

/-- The polynomial `Σ (-1)^k·C_k/2^127·t^k` of the small path. -/
def eaQs (C : List ℕ) : List ℚ := (List.range 12).map fun i => (-1) ^ i * (C.getD i 0 : ℚ) / 2 ^ 127

/-- The check of the small path's data. -/
def EASmallOK (C : List ℕ) : Bool :=
  C.length == 12 && l64HorOK C &&
    decide (erfSmallErrK 160 (eaQs C) (1 / 256) 12 140 1 ≤ 3 / 10 / 2 ^ 127) &&
    decide (plip (eaQs C) (1 / 256) ≤ 2 / 5) &&
    decide (112 / 100 + 1 / 2 ^ 127 ≤ (eaQs C).headD 0 - 1 / 256 * pabs (eaQs C).tail (1 / 256)) &&
    decide ((eaQs C).headD 0 + 1 / 256 * pabs (eaQs C).tail (1 / 256) + 1 / 2 ^ 127 ≤ 113 / 100)

private theorem pv_head (l : List ℚ) (t : ℝ) : pv l t = l.headD 0 + t * pv l.tail t := by
  cases l <;> simp

/-- Horner's sum on `C` is `2^127·pv (eaQs C)`. -/
private theorem sum_eq_pv {C : List ℕ} (hl : C.length = 12) (u : ℝ) :
    ∑ i ∈ Finset.range C.length, (C.getD i 0 : ℝ) * ((if false = true then 1 else -1) * u) ^ i =
      2 ^ 127 * pv (eaQs C) u := by
  rw [eaQs, pv_map_range, hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, mul_pow]
  push_cast
  field_simp

/-- `|x| < 1/16` and its parts. -/
private theorem small_word {x : Binary64} (fx : Fin64 x) (hx0 : val x ≠ 0)
    (hs : eaIsSmall (ExecFloat.Binary.toNatBits x)) :
    1 ≤ eaM (ExecFloat.Binary.toNatBits x) ∧ eaM (ExecFloat.Binary.toNatBits x) < 2 ^ 53 ∧
      1 ≤ eaK (ExecFloat.Binary.toNatBits x) ∧ eaK (ExecFloat.Binary.toNatBits x) ≤ 1018 ∧
      (eaE (ExecFloat.Binary.toNatBits x) = 0 → eaK (ExecFloat.Binary.toNatBits x) = 1 ∧
        eaM (ExecFloat.Binary.toNatBits x) < 2 ^ 52) ∧
      (eaE (ExecFloat.Binary.toNatBits x) ≠ 0 → eaK (ExecFloat.Binary.toNatBits x) = eaE (ExecFloat.Binary.toNatBits x) ∧
        2 ^ 52 ≤ eaM (ExecFloat.Binary.toNatBits x)) := by
  have ha := ea_abs fx
  set w := ExecFloat.Binary.toNatBits x
  have hE : eaE w ≤ 1018 := by unfold eaE; unfold eaIsSmall at hs; omega
  have hM0 : eaM w ≠ 0 := by
    intro h; rw [h] at ha; simp only [Nat.cast_zero, zero_mul, abs_eq_zero] at ha; exact hx0 ha
  have hf : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  by_cases h0 : eaE w = 0
  · have hM : eaM w = w % 2 ^ 52 := by unfold eaM; simp only [h0, ↓reduceIte, Nat.add_zero]
    have hK : eaK w = 1 := by unfold eaK; simp only [h0, ↓reduceIte]
    rw [hM] at hM0 ⊢
    rw [hK]
    exact ⟨by omega, by omega, le_rfl, by norm_num, fun _ => ⟨rfl, hf⟩, fun h => absurd h0 h⟩
  · have hM : eaM w = w % 2 ^ 52 + 2 ^ 52 := by unfold eaM; simp only [h0, ↓reduceIte]
    have hK : eaK w = eaE w := by unfold eaK; simp only [h0, ↓reduceIte]
    rw [hM, hK]
    exact ⟨by omega, by omega, by omega, hE, fun h => absurd h h0, fun _ => ⟨rfl, by omega⟩⟩

/-- `A = ⌊|x|·2^128⌋`. -/
private theorem eaA_spec {M E K : ℕ} (hM : M < 2 ^ 53) (hK : E < 819 → K ≤ 818)
    (hKE : 819 ≤ E → K = E) :
    ((eaA M E : ℕ) : ℝ) ≤ M * 2 ^ ((K : ℤ) - 1075) * 2 ^ 128 ∧
      (M : ℝ) * 2 ^ ((K : ℤ) - 1075) * 2 ^ 128 < eaA M E + 1 := by
  unfold eaA
  by_cases hE : E < 819
  · simp only [hE, ↓reduceIte, Nat.cast_zero, zero_add]
    have hK' := hK hE
    have h1 : (2 : ℝ) ^ ((K : ℤ) - 1075) ≤ 2 ^ (-257 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast hM
    have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < 2 ^ ((K : ℤ) - 1075) := zpow_pos (by norm_num) _
    constructor
    · positivity
    · calc (M : ℝ) * 2 ^ ((K : ℤ) - 1075) * 2 ^ 128 ≤ 2 ^ 53 * 2 ^ (-257 : ℤ) * 2 ^ 128 := by
            gcongr
      _ < 1 := by norm_num
  · simp only [hE, ↓reduceIte]
    rw [hKE (by omega)]
    set N := M * 2 ^ (E - 819)
    have hN : (M : ℝ) * 2 ^ ((E : ℤ) - 1075) * 2 ^ 128 = (N : ℝ) / 2 ^ 128 := by
      simp only [N]; push_cast
      rw [show ((E : ℤ) - 1075) = ((E - 819 : ℕ) : ℤ) - 256 by omega, zpow_sub₀ (by norm_num),
        zpow_natCast]
      field_simp
    rw [hN]
    have d1 : N / 2 ^ 128 * 2 ^ 128 ≤ N := Nat.div_mul_le_self _ _
    have d2 : N < (N / 2 ^ 128 + 1) * 2 ^ 128 := by
      have := Nat.lt_div_mul_add (a := N) (b := 2 ^ 128) (by positivity)
      rw [add_mul, one_mul]; exact this
    have d1' : ((N / 2 ^ 128 : ℕ) : ℝ) * 2 ^ 128 ≤ N := by exact_mod_cast d1
    have d2' : (N : ℝ) < ((N / 2 ^ 128 : ℕ) + 1) * 2 ^ 128 := by exact_mod_cast d2
    constructor
    · rw [le_div_iff₀ (by norm_num)]; exact d1'
    · rw [div_lt_iff₀ (by norm_num)]; exact d2'

/-- `u = ⌊A²/2^128⌋/2^128` is within `(9/8)/2^128` below `a²`. -/
private theorem U_spec {A : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 16) (h1 : (A : ℝ) ≤ a * 2 ^ 128)
    (h2 : a * 2 ^ 128 < A + 1) :
    A * A / 2 ^ 128 ≤ 2 ^ 120 ∧
      ((A * A / 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 ≤ a ^ 2 ∧
      a ^ 2 - ((A * A / 2 ^ 128 : ℕ) : ℝ) / 2 ^ 128 ≤ 9 / 8 / 2 ^ 128 := by
  set U := A * A / 2 ^ 128
  have d1 : U * 2 ^ 128 ≤ A * A := Nat.div_mul_le_self _ _
  have d2 : A * A < (U + 1) * 2 ^ 128 := by
    have := Nat.lt_div_mul_add (a := A * A) (b := 2 ^ 128) (by positivity)
    rw [add_mul, one_mul]; exact this
  have d1' : (U : ℝ) * 2 ^ 128 ≤ A * A := by exact_mod_cast d1
  have d2' : (A : ℝ) * A < (U + 1) * 2 ^ 128 := by exact_mod_cast d2
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  set α := (A : ℝ) / 2 ^ 128
  have hα1 : α ≤ a := by simp only [α]; rw [div_le_iff₀ (by norm_num)]; exact h1
  have hα2 : a - α < 1 / 2 ^ 128 := by
    have e : a - α = (a * 2 ^ 128 - A) / 2 ^ 128 := by simp only [α]; field_simp
    rw [e, div_lt_div_iff_of_pos_right (by norm_num)]; linarith only [h2]
  have hα0 : 0 ≤ α := by positivity
  have hAA : (A : ℝ) * A = α ^ 2 * 2 ^ 256 := by simp only [α]; field_simp
  have hu1 : (U : ℝ) / 2 ^ 128 ≤ α ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith only [d1', hAA]
  have hu2 : α ^ 2 - 1 / 2 ^ 128 < (U : ℝ) / 2 ^ 128 := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith only [d2', hAA]
  have hsq : a ^ 2 - α ^ 2 ≤ 1 / 8 / 2 ^ 128 := by
    have e : a ^ 2 - α ^ 2 = (a - α) * (a + α) := by ring
    rw [e]
    have : a + α ≤ 1 / 8 := by linarith only [hα1, ha]
    have hp : 0 ≤ a - α := by linarith only [hα1]
    calc (a - α) * (a + α) ≤ 1 / 2 ^ 128 * (1 / 8) :=
          mul_le_mul hα2.le this (by linarith only [hα0, ha0]) (by norm_num)
      _ = 1 / 8 / 2 ^ 128 := by ring
  have hαa : α ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hα0 hα1 2
  refine ⟨?_, by linarith only [hu1, hαa], by linarith only [hu2, hsq]⟩
  have : (U : ℝ) < 2 ^ 120 + 1 := by
    have h3 : α ^ 2 < 1 / 256 := by nlinarith only [hα1, hα0, ha]
    have : (U : ℝ) / 2 ^ 128 < 1 / 256 := lt_of_le_of_lt hu1 h3
    rw [div_lt_iff₀ (by norm_num)] at this; linarith only [this]
  have : U < 2 ^ 120 + 1 := by exact_mod_cast this
  omega

/-- **`V` near `y = erf |x|·2^(1202 - K)`**, and the bounds of `y`. -/
theorem eaSmallV_err {C : List ℕ} (hC : EASmallOK C = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : eaIsSmall (ExecFloat.Binary.toNatBits x)) :
    |(eaV C (ExecFloat.Binary.toNatBits x) : ℝ) -
        erf |val x| * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x))| ≤
      15 / 4 * eaM (ExecFloat.Binary.toNatBits x) ∧
      112 / 100 * eaM (ExecFloat.Binary.toNatBits x) * 2 ^ 127 ≤
        erf |val x| * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x)) ∧
      erf |val x| * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x)) ≤
        113 / 100 * eaM (ExecFloat.Binary.toNatBits x) * 2 ^ 127 := by
  simp only [EASmallOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨hl, hok⟩, hser⟩, hlip⟩, hlo⟩, hhi⟩ := hC
  obtain ⟨m1, m2, k1, k2, hsub, hnorm⟩ := small_word fx hx0 hs
  have ha := ea_abs fx
  set w := ExecFloat.Binary.toNatBits x
  set M := eaM w
  set K := eaK w
  set a := |val x|
  have ha0 : 0 < a := abs_pos.2 hx0
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast m1
  have hp : (0 : ℝ) < 2 ^ ((K : ℤ) - 1075) := zpow_pos (by norm_num) _
  have ha16 : a < 1 / 16 := by
    rw [ha]
    have h1 : (2 : ℝ) ^ ((K : ℤ) - 1075) ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM' : (M : ℝ) < 2 ^ 53 := by exact_mod_cast m2
    calc (M : ℝ) * 2 ^ ((K : ℤ) - 1075) < 2 ^ 53 * 2 ^ (-57 : ℤ) :=
          mul_lt_mul hM' h1 hp (by norm_num)
      _ = 1 / 16 := by norm_num
  -- `A` and `U`
  obtain ⟨A1, A2⟩ := eaA_spec (E := eaE w) (K := K) m2
    (fun h => by
      by_cases h0 : eaE w = 0
      · rw [(hsub h0).1]; norm_num
      · rw [(hnorm h0).1]; omega)
    (fun h => (hnorm (by omega)).1)
  rw [← ha] at A1 A2
  set A := eaA M (eaE w)
  obtain ⟨U0, U1, U2⟩ := U_spec ha0.le ha16 A1 A2
  set U := A * A / 2 ^ 128
  -- Horner's scheme
  obtain ⟨-, hT⟩ := l64Hor_spec false U0 (fun i => (C.getD i 0 : ℝ)) C 0
    (by intro h; rw [h] at hl; simp at hl) hok (fun i _ => by simp)
  simp only [Nat.zero_add] at hT
  rw [sum_eq_pv hl] at hT
  set T := l64Hor false U C
  set u := (U : ℝ) / 2 ^ 128
  -- the polynomial at `u` and at `a²`
  have hu0 : 0 ≤ u := by positivity
  have ha2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [ha16, ha0]
  have hlip' := abs_pv_sub_le (R := 1 / 256) (x := u) (y := a ^ 2)
    (by rw [abs_of_nonneg hu0]; push_cast; linarith only [U1, ha2])
    (by rw [abs_of_nonneg (sq_nonneg a)]; push_cast; exact ha2) (eaQs C)
  have hlipR : ((plip (eaQs C) (1 / 256) : ℚ) : ℝ) ≤ 2 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hlip; push_cast at this; exact this
  have hplip0 : (0 : ℝ) ≤ ((plip (eaQs C) (1 / 256) : ℚ) : ℝ) := by
    exact_mod_cast plip_nonneg (by norm_num) _
  have hdu : |u - a ^ 2| ≤ 9 / 8 / 2 ^ 128 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [U1])]; exact U2
  have hL : |pv (eaQs C) u - pv (eaQs C) (a ^ 2)| ≤ 2 / 5 * (9 / 8 / 2 ^ 128) :=
    hlip'.trans (mul_le_mul hlipR hdu (abs_nonneg _) (by norm_num))
  have hS := abs_sub_erf_div_leK 160 (qs := eaQs C) (W := 1 / 256) (N := 12) (n := 140) one_pos ha0
    (by push_cast; exact ha2)
  have hSR : ((erfSmallErrK 160 (eaQs C) (1 / 256) 12 140 1 : ℚ) : ℝ) ≤ 3 / 10 / 2 ^ 127 := by
    have := (Rat.cast_le (K := ℝ)).2 hser; push_cast at this; exact this
  -- `T` near `G·2^127`
  set G := erf a / a
  have hTG : |(T : ℝ) - G * 2 ^ 127| ≤ 15 / 4 := by
    have e : (T : ℝ) - G * 2 ^ 127 = ((T : ℝ) - 2 ^ 127 * pv (eaQs C) u) +
        2 ^ 127 * (pv (eaQs C) u - pv (eaQs C) (a ^ 2)) + 2 ^ 127 * (pv (eaQs C) (a ^ 2) - G) := by
      ring
    rw [e]
    have b2 : |(2 : ℝ) ^ 127 * (pv (eaQs C) u - pv (eaQs C) (a ^ 2))| ≤ 2 ^ 127 * (2 / 5 * (9 / 8 / 2 ^ 128)) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left hL (by norm_num)
    have b3 : |(2 : ℝ) ^ 127 * (pv (eaQs C) (a ^ 2) - G)| ≤ 2 ^ 127 * (3 / 10 / 2 ^ 127) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; exact mul_le_mul_of_nonneg_left (hS.trans hSR) (by norm_num)
    calc _ ≤ |(T : ℝ) - 2 ^ 127 * pv (eaQs C) u| + |(2 : ℝ) ^ 127 * (pv (eaQs C) u - pv (eaQs C) (a ^ 2))| +
          |(2 : ℝ) ^ 127 * (pv (eaQs C) (a ^ 2) - G)| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 3 + 2 ^ 127 * (2 / 5 * (9 / 8 / 2 ^ 128)) + 2 ^ 127 * (3 / 10 / 2 ^ 127) := by
          exact add_le_add (add_le_add hT b2) b3
      _ ≤ 15 / 4 := by norm_num
  -- the bounds of `G`
  have hG : 112 / 100 ≤ G ∧ G ≤ 113 / 100 := by
    have hb := abs_pv_le (r := 1 / 256) (s := a ^ 2)
      (by rw [abs_of_nonneg (sq_nonneg a)]; push_cast; exact ha2) (eaQs C).tail
    have hh := pv_head (eaQs C) (a ^ 2)
    have hlo' : (112 / 100 : ℝ) + 1 / 2 ^ 127 ≤ ((eaQs C).headD 0 : ℝ) - 1 / 256 * pabs (eaQs C).tail (1 / 256) := by
      have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this; exact this
    have hhi' : ((eaQs C).headD 0 : ℝ) + 1 / 256 * pabs (eaQs C).tail (1 / 256) + 1 / 2 ^ 127 ≤ 113 / 100 := by
      have := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at this; exact this
    have hx : |a ^ 2 * pv (eaQs C).tail (a ^ 2)| ≤ 1 / 256 * pabs (eaQs C).tail (1 / 256) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul ha2 hb (abs_nonneg _) (by norm_num)
    have hS' := hS.trans hSR
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    obtain ⟨s1, s2⟩ := abs_le.1 hS'
    constructor <;> nlinarith only [x1, x2, s1, s2, hh, hlo', hhi']
  -- `V = M·T`
  have hy : erf a * 2 ^ ((1202 : ℤ) - K) = G * M * 2 ^ 127 := by
    simp only [G]
    rw [ha]
    have : (2 : ℝ) ^ ((1202 : ℤ) - K) = 2 ^ 127 / 2 ^ ((K : ℤ) - 1075) := by
      rw [show (1202 : ℤ) - K = 127 - ((K : ℤ) - 1075) by ring, zpow_sub₀ (by norm_num)]; norm_num
    rw [this, ← ha]
    field_simp
    rw [ha]; ring
  have hV : (eaV C w : ℝ) = M * T := by simp only [eaV]; push_cast; rfl
  rw [hy, hV]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (M : ℝ) * T - G * M * 2 ^ 127 = M * ((T : ℝ) - G * 2 ^ 127) by ring, abs_mul,
      abs_of_pos (by linarith only [hM1]), mul_comm]
    exact mul_le_mul_of_nonneg_right hTG (by linarith only [hM1])
  · have := mul_le_mul_of_nonneg_right hG.1 (by positivity : (0 : ℝ) ≤ M * 2 ^ 127)
    linarith only [this]
  · have := mul_le_mul_of_nonneg_right hG.2 (by positivity : (0 : ℝ) ≤ M * 2 ^ 127)
    linarith only [this]

/-- The grid point `(K - 1 + j)·2^53 + c` of the small path is `c·2^(126 + j)/2^(1202 - K)`. -/
private theorem g54_small {K j c : ℕ} (hK : 1 ≤ K) (hc : c ≤ 2 ^ 54)
    (h : (K = 1 ∧ j = 0) ∨ 2 ^ 53 ≤ c) :
    g54 ((K - 1 + j) * 2 ^ 53 + c) = c * 2 ^ (126 + j) * 2 ^ ((K : ℤ) - 1202) := by
  by_cases hc1 : 2 ^ 53 ≤ c
  · have e : (K - 1 + j) * 2 ^ 53 + c = (K + j) * 2 ^ 53 + (c - 2 ^ 53) := by
      have : (K - 1 + j) * 2 ^ 53 + 2 ^ 53 = (K + j) * 2 ^ 53 := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    rw [e, g54_pt (by omega) hc1 hc, mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  · obtain ⟨rfl, rfl⟩ := h.resolve_right hc1
    simp only [Nat.sub_self, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    unfold g54
    simp only [show c < 2 ^ 53 by omega, ↓reduceIte]
    rw [mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    norm_num

/-- The cell of `V` in the small path: `1 ≤ b < 2^54`, and `b ≥ 2^53` unless `x` is subnormal. -/
private theorem small_b {V M K : ℕ} {y : ℝ} (hV : |(V : ℝ) - y| ≤ 15 / 4 * M)
    (y1 : 112 / 100 * M * 2 ^ 127 ≤ y) (y2 : y ≤ 113 / 100 * M * 2 ^ 127) (m1 : 1 ≤ M)
    (hM : (K = 1 ∧ M < 2 ^ 52) ∨ 2 ^ 52 ≤ M ∧ M < 2 ^ 53) :
    2 ≤ V / 2 ^ (126 + eaJ V) ∧ V / 2 ^ (126 + eaJ V) < 2 ^ 54 ∧
      ((K = 1 ∧ eaJ V = 0) ∨ 2 ^ 53 ≤ V / 2 ^ (126 + eaJ V)) := by
  obtain ⟨v1, v2⟩ := abs_le.1 hV
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast m1
  have hlo : (2 : ℝ) ^ 127 ≤ V := by nlinarith only [v1, y1, hM1]
  have hlo' : 2 ^ 127 ≤ V := by exact_mod_cast hlo
  rcases hM with ⟨hK, hM2⟩ | ⟨hM2, hM3⟩
  · have hM' : (M : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hM2.le
    have : (V : ℝ) < 2 ^ 180 := by nlinarith only [v2, y2, hM']
    have hV' : V < 2 ^ 180 := by exact_mod_cast this
    have hj : eaJ V = 0 := by unfold eaJ; simp only [show ¬ 2 ^ 180 ≤ V by omega, ↓reduceIte]
    rw [hj]
    refine ⟨?_, ?_, Or.inl ⟨hK, rfl⟩⟩ <;> omega
  · have hM' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast hM2
    have hM'' : (M : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM3.le
    have : (2 : ℝ) ^ 179 ≤ V := by nlinarith only [v1, y1, hM']
    have h179 : 2 ^ 179 ≤ V := by exact_mod_cast this
    have : (V : ℝ) < 2 ^ 181 := by nlinarith only [v2, y2, hM'']
    have h181 : V < 2 ^ 181 := by exact_mod_cast this
    unfold eaJ
    by_cases hj : 2 ^ 180 ≤ V
    · simp only [hj, ↓reduceIte]
      refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega
    · simp only [hj, ↓reduceIte]
      refine ⟨?_, ?_, Or.inr ?_⟩ <;> omega

/-- The facts of the small path: `V`, `y`, `b` and the grid. -/
private theorem small_facts {C : List ℕ} (hC : EASmallOK C = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : eaIsSmall (ExecFloat.Binary.toNatBits x)) :
    |((eaV C (ExecFloat.Binary.toNatBits x)) : ℝ) - erf |val x| * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x))| ≤ 15 / 4 * eaM (ExecFloat.Binary.toNatBits x) ∧ 112 / 100 * eaM (ExecFloat.Binary.toNatBits x) * 2 ^ 127 ≤ erf |val x| * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x)) ∧ 1 ≤ eaM (ExecFloat.Binary.toNatBits x) ∧ 2 ≤ (eaV C (ExecFloat.Binary.toNatBits x)) / 2 ^ (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x))) ∧
      (∀ c, (c = (eaV C (ExecFloat.Binary.toNatBits x)) / 2 ^ (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x))) ∨ c = (eaV C (ExecFloat.Binary.toNatBits x)) / 2 ^ (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x))) + 1) →
        g54 ((eaK (ExecFloat.Binary.toNatBits x) - 1 + eaJ (eaV C (ExecFloat.Binary.toNatBits x))) * 2 ^ 53 + c) * 2 ^ ((1202 : ℤ) - eaK (ExecFloat.Binary.toNatBits x)) = c * 2 ^ (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x)))) := by
  obtain ⟨hV, y1, y2⟩ := eaSmallV_err hC fx hx0 hs
  obtain ⟨m1, m2, k1, -, hsub, hnorm⟩ := small_word fx hx0 hs
  set w := ExecFloat.Binary.toNatBits x
  set V := eaV C w
  have hM : (eaK w = 1 ∧ eaM w < 2 ^ 52) ∨ 2 ^ 52 ≤ eaM w ∧ eaM w < 2 ^ 53 := by
    by_cases h0 : eaE w = 0
    · exact Or.inl (hsub h0)
    · exact Or.inr ⟨(hnorm h0).2, m2⟩
  obtain ⟨b1, b2, b3⟩ := small_b hV y1 y2 m1 hM
  refine ⟨hV, y1, m1, b1, fun c hc => ?_⟩
  have hc2 : c ≤ 2 ^ 54 := by rcases hc with rfl | rfl <;> omega
  have hc3 : (eaK w = 1 ∧ eaJ V = 0) ∨ 2 ^ 53 ≤ c := by
    rcases b3 with h | h
    · exact Or.inl h
    · right; rcases hc with rfl | rfl <;> omega
  rw [g54_small k1 hc2 hc3, mul_assoc, ← zpow_add₀ (by norm_num)]
  simp

/-- **The small path**: a nonzero result is the cell of `erf |x|`. -/
theorem eaSmall_spec {C : List ℕ} (hC : EASmallOK C = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : eaIsSmall (ExecFloat.Binary.toNatBits x))
    (hn : eaSmall C (ExecFloat.Binary.toNatBits x) ≠ 0) :
    g54 (eaSmall C (ExecFloat.Binary.toNatBits x)) < erf |val x| ∧
      erf |val x| < g54 (eaSmall C (ExecFloat.Binary.toNatBits x) + 1) := by
  obtain ⟨hV, -, m1, -, hg⟩ := small_facts hC fx hx0 hs
  set w := ExecFloat.Binary.toNatBits x
  set V := eaV C w
  set j := eaJ V
  set b := V / 2 ^ (126 + j)
  set y := erf |val x| * 2 ^ ((1202 : ℤ) - eaK w)
  have hsm : eaSmall C w = if eaDec V (126 + j) (4 * eaM w) = true then
      (eaK w - 1 + j) * 2 ^ 53 + V / 2 ^ (126 + j) else 0 := rfl
  have hdec : eaDec V (126 + j) (4 * eaM w) = true := by
    by_contra hc; apply hn; rw [hsm]; simp only [hc, ↓reduceIte]
  have hN : eaSmall C w = (eaK w - 1 + j) * 2 ^ 53 + b := by rw [hsm]; simp only [hdec, ↓reduceIte]; rfl
  have hM1 : (1 : ℝ) ≤ eaM w := by exact_mod_cast m1
  obtain ⟨c1, c2⟩ := dec_cell hV (by push_cast; linarith only [hM1]) hdec
  have g0 := hg b (Or.inl rfl)
  have g1 := hg (b + 1) (Or.inr rfl)
  have hQ : (0 : ℝ) < 2 ^ ((1202 : ℤ) - eaK w) := zpow_pos (by norm_num) _
  rw [hN, show (eaK w - 1 + j) * 2 ^ 53 + b + 1 = (eaK w - 1 + j) * 2 ^ 53 + (b + 1) by ring]
  constructor
  · rw [← mul_lt_mul_iff_of_pos_right hQ, g0]; exact c1
  · rw [← mul_lt_mul_iff_of_pos_right hQ, g1]; push_cast; exact c2

/-- A nonzero result of the small path is past the first two points of the grid. -/
theorem eaSmall_two {C : List ℕ} (hC : EASmallOK C = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : eaIsSmall (ExecFloat.Binary.toNatBits x))
    (hn : eaSmall C (ExecFloat.Binary.toNatBits x) ≠ 0) : 2 ≤ eaSmall C (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨-, -, -, b2, -⟩ := small_facts hC fx hx0 hs
  have hsm : eaSmall C (ExecFloat.Binary.toNatBits x) =
      if eaDec (eaV C (ExecFloat.Binary.toNatBits x)) (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x)))
        (4 * eaM (ExecFloat.Binary.toNatBits x)) = true then
      (eaK (ExecFloat.Binary.toNatBits x) - 1 + eaJ (eaV C (ExecFloat.Binary.toNatBits x))) * 2 ^ 53 +
        eaV C (ExecFloat.Binary.toNatBits x) / 2 ^ (126 + eaJ (eaV C (ExecFloat.Binary.toNatBits x)))
      else 0 := rfl
  rw [hsm] at hn ⊢
  split_ifs at hn ⊢
  · omega
  · exact absurd rfl hn

/-- **The small path decides**, when `erf |x|` is farther than `erf |x|/2^119` from the grid. -/
theorem eaSmall_ne {C : List ℕ} (hC : EASmallOK C = true) {x : Binary64} (fx : Fin64 x)
    (hx0 : val x ≠ 0) (hs : eaIsSmall (ExecFloat.Binary.toNatBits x))
    (hT : ∀ n : ℕ, erf |val x| / 2 ^ 119 < abs (g54 n - erf |val x|)) :
    eaSmall C (ExecFloat.Binary.toNatBits x) ≠ 0 := by
  obtain ⟨hV, y1, m1, b1, hg⟩ := small_facts hC fx hx0 hs
  set w := ExecFloat.Binary.toNatBits x
  set V := eaV C w
  set j := eaJ V
  set b := V / 2 ^ (126 + j)
  set y := erf |val x| * 2 ^ ((1202 : ℤ) - eaK w)
  have hM1 : (1 : ℝ) ≤ eaM w := by exact_mod_cast m1
  have hQ : (0 : ℝ) < 2 ^ ((1202 : ℤ) - eaK w) := zpow_pos (by norm_num) _
  have far : ∀ c, (c = b ∨ c = b + 1) →
      ((4 * eaM w : ℕ) : ℝ) + 15 / 4 * eaM w < |y - (c : ℝ) * 2 ^ (126 + j)| := by
    intro c hc2
    have h := hT ((eaK w - 1 + j) * 2 ^ 53 + c)
    have h2 := mul_lt_mul_of_pos_right h hQ
    rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, hg c hc2, abs_sub_comm] at h2
    have e : erf |val x| / 2 ^ 119 * 2 ^ ((1202 : ℤ) - eaK w) = y / 2 ^ 119 := by
      simp only [y]; ring
    rw [e] at h2
    push_cast
    have : 112 / 100 * (eaM w : ℝ) * 2 ^ 127 / 2 ^ 119 ≤ y / 2 ^ 119 :=
      div_le_div_of_nonneg_right y1 (by norm_num)
    nlinarith only [h2, this, hM1]
  have hd := dec_ok (s := 126 + j) (e := 4 * eaM w) hV (by
      have := far b (Or.inl rfl); push_cast at this ⊢; exact this)
    (by have := far (b + 1) (Or.inr rfl); push_cast at this ⊢; exact this)
  have hsm : eaSmall C w = if eaDec V (126 + j) (4 * eaM w) = true then
      (eaK w - 1 + j) * 2 ^ 53 + V / 2 ^ (126 + j) else 0 := rfl
  rw [hsm]
  simp only [hd, ↓reduceIte]
  omega

end Mathri.Erf
