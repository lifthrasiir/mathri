/-
What a passing `Mathri.LaneGeo.check` says about real numbers and binary32 rounding.

* `roundAt_eq_of_near`: a real within less than half of `2^K` of a grid point `N·2^K` rounds to it,
  when its rounding is a multiple of `2^K` (`roundAt_mul_of_le`, `roundAt_mul_of_binade`).
* `sep_near`: if `lo ≤ 2^P·y ≤ hi`, `2^P·b ≤ mg` and `Sep s lo hi mg`, then `y - b` and `y + b`
  are both within less than half of `2^(s-P)` of the same multiple of `2^(s-P)`.
* `fl_le`, `le_cl`, `geo_le`, `le_geo`, `chain_le`, `le_chain`: the scalars of the lanes enclose a
  geometric sequence.
* `le_of_sqUp`, `ge_of_sqDn`: scaled bounds on `β^(1/2^s)` from a chain of squarings.
-/
import Mathri.F32.EFT
import Mathri.F32.LaneGeo

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.LaneGeo

/-! ## Rounding near a grid point -/

/-- A real within less than half of `2^K` of the grid point `N·2^K` rounds to it, when its
rounding is a multiple of `2^K`. -/
theorem roundAt_eq_of_near {z : ℝ} {N K : ℤ} (hmul : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K)
    (hg : OnGrid ((N : ℝ) * 2 ^ K)) (h : |z - N * 2 ^ K| < 2 ^ K / 2) :
    Model.roundAt fmt z = N * 2 ^ K := by
  obtain ⟨m, hm⟩ := hmul
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hr := round_nearest hg z
  have hd : |((m - N : ℤ) : ℝ)| * 2 ^ K < 2 ^ K := by
    have : |(m : ℝ) * 2 ^ K - N * 2 ^ K| < 2 ^ K := by
      calc |(m : ℝ) * 2 ^ K - N * 2 ^ K|
          ≤ |(m : ℝ) * 2 ^ K - z| + |z - N * 2 ^ K| := abs_sub_le _ _ _
        _ < 2 ^ K / 2 + 2 ^ K / 2 := by
          have : |(m : ℝ) * 2 ^ K - z| ≤ |N * 2 ^ K - z| := hm ▸ hr
          rw [abs_sub_comm (N * 2 ^ K : ℝ) z] at this
          linarith
        _ = 2 ^ K := by ring
    rwa [show (m : ℝ) * 2 ^ K - N * 2 ^ K = ((m - N : ℤ) : ℝ) * 2 ^ K by push_cast; ring,
      abs_mul, abs_of_pos hK] at this
  have h1 : |((m - N : ℤ) : ℝ)| < 1 := by
    by_contra hc; have hc := not_lt.1 hc; nlinarith
  have h2 : m - N = 0 := by
    have : |m - N| < 1 := by exact_mod_cast h1
    exact abs_lt.1 this |>.elim (fun a b => by omega)
  rw [hm, show m = N by omega]

/-- Below the normal range every rounding is a multiple of `2^-149`, so of any `2^K`, `K ≤ -149`. -/
theorem roundAt_mul_of_le (z : ℝ) {K : ℤ} (hK : K ≤ -149) :
    ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
  obtain ⟨m, e, he, -, he'⟩ := onGrid_roundAt z
  refine ⟨m * 2 ^ (e - K).toNat, ?_⟩
  rw [he]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- In `[2^(K+23), 2^(K+25))` (two binades) every rounding is a multiple of `2^K`. -/
theorem roundAt_mul_of_binade {z : ℝ} {K : ℤ} (hK : -148 ≤ K) (h1 : (2 : ℝ) ^ (K + 23) ≤ z)
    (h2 : z < 2 ^ (K + 25)) : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
  have hz : 0 < z := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
  by_cases h3 : z < 2 ^ (K + 24)
  · obtain ⟨-, n, hn⟩ := round_near z (K + 23) (by omega) (by rwa [abs_of_pos hz])
      (by rwa [abs_of_pos hz, show K + 23 + 1 = K + 24 by ring])
    exact ⟨n, by rw [hn]; congr 2; ring⟩
  · have h3 := not_lt.1 h3
    obtain ⟨-, n, hn⟩ := round_near z (K + 24) (by omega) (by rwa [abs_of_pos hz])
      (by rwa [abs_of_pos hz, show K + 24 + 1 = K + 25 by ring])
    refine ⟨2 * n, ?_⟩
    rw [hn, show K + 24 - 23 = K + 1 by ring, zpow_add_one₀ (by norm_num)]; push_cast; ring

/-! ## From the lanes to the reals -/


/-- A separated lane: `y - b` and `y + b` are within less than half of `2^(s-P)` of the same
multiple of `2^(s-P)`. -/
theorem sep_near {s P lo hi mg : ℕ} (h : Sep s lo hi mg) (hs : 1 ≤ s) {y b : ℝ}
    (hlo : (lo : ℝ) ≤ 2 ^ P * y) (hhi : 2 ^ P * y ≤ hi) (hb : 0 ≤ b) (hbm : 2 ^ P * b ≤ mg)
    {z : ℝ} (hz : z = y - b ∨ z = y + b) :
    |z - sepN s hi mg * 2 ^ ((s : ℤ) - P)| < 2 ^ ((s : ℤ) - P) / 2 := by
  obtain ⟨hmg, hsep⟩ := h
  set N := sepN s hi mg
  have hs2 : (2 : ℕ) ^ s = 2 * 2 ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- the two floors in naturals
  have hN1 : N * 2 ^ s ≤ lo + (2 ^ (s - 1) - 1) - mg := by
    rw [show N = (lo + (2 ^ (s - 1) - 1) - mg) / 2 ^ s from hsep.symm]
    exact Nat.div_mul_le_self _ _
  have hN2 : hi + mg + 2 ^ (s - 1) < (N + 1) * 2 ^ s := by
    have := Nat.lt_div_mul_add (a := hi + mg + 2 ^ (s - 1)) (Nat.two_pow_pos s)
    unfold N sepN; linarith
  have hp : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hN1' : (N : ℝ) * 2 ^ s + 1 + mg ≤ lo + 2 ^ (s - 1) := by
    have : N * 2 ^ s + 1 + mg ≤ lo + 2 ^ (s - 1) := by omega
    exact_mod_cast this
  have hN2' : (hi : ℝ) + mg + 2 ^ (s - 1) < (N + 1) * 2 ^ s := by exact_mod_cast hN2
  have hs2' : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by exact_mod_cast hs2
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hzP : (N : ℝ) * 2 ^ s - 2 ^ (s - 1) < 2 ^ P * z ∧
      2 ^ P * z < (N : ℝ) * 2 ^ s + 2 ^ (s - 1) := by
    rcases hz with rfl | rfl <;> constructor <;> nlinarith
  have hsP : (2 : ℝ) ^ ((s : ℤ) - P) = 2 ^ s / 2 ^ P := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have key : |2 ^ P * z - N * 2 ^ s| < 2 ^ (s - 1) :=
    abs_lt.2 ⟨by linarith [hzP.1], by linarith [hzP.2]⟩
  rw [hsP, show z - N * (2 ^ s / 2 ^ P) = (2 ^ P * z - N * 2 ^ s) / 2 ^ P by field_simp,
    abs_div, abs_of_pos hP, show (2 : ℝ) ^ s / 2 ^ P / 2 = 2 ^ (s - 1) / 2 ^ P by
      rw [hs2']; ring]
  exact div_lt_div_of_pos_right key hP

/-! ## Enclosures of the lane scalars -/

open FloatLib.Numerics.Packed in
theorem fl_le (P a c : ℕ) : (fl P a c : ℝ) ≤ a * c / 2 ^ P := by
  unfold fl
  rw [Nat.shiftRight_eq_div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (a * c) (2 ^ P)

open FloatLib.Numerics.Packed in
theorem le_cl (P a c : ℕ) : (a * c : ℝ) / 2 ^ P ≤ cl P a c := by
  unfold cl
  rw [Nat.shiftRight_eq_div_pow, pow2_eq, div_le_iff₀ (by positivity)]
  have : a * c ≤ (a * c + (2 ^ P - 1)) / 2 ^ P * 2 ^ P := by
    have := Nat.lt_div_mul_add (a := a * c + (2 ^ P - 1)) (Nat.two_pow_pos P)
    have := Nat.one_le_two_pow (n := P)
    omega
  exact_mod_cast this

theorem fl_le_mul {P a c : ℕ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : (a : ℝ) ≤ 2 ^ P * X)
    (hc : (c : ℝ) ≤ 2 ^ P * Y) : (fl P a c : ℝ) ≤ 2 ^ P * (X * Y) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  calc (fl P a c : ℝ) ≤ a * c / 2 ^ P := fl_le P a c
    _ ≤ (2 ^ P * X) * (2 ^ P * Y) / 2 ^ P := by gcongr
    _ = 2 ^ P * (X * Y) := by field_simp

theorem mul_le_cl {P a c : ℕ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 2 ^ P * X ≤ (a : ℝ))
    (hc : 2 ^ P * Y ≤ (c : ℝ)) : 2 ^ P * (X * Y) ≤ (cl P a c : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  calc 2 ^ P * (X * Y) = (2 ^ P * X) * (2 ^ P * Y) / 2 ^ P := by field_simp
    _ ≤ a * c / 2 ^ P := by gcongr <;> positivity
    _ ≤ cl P a c := le_cl P a c

theorem pow_mod_two (ρ : ℝ) (j : ℕ) : ρ ^ (j % 2) * (ρ ^ 2) ^ (j / 2) = ρ ^ j := by
  rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The lower scalar of a base lane is below `2^P · X · ρ^j`. -/
theorem geo_le (P : ℕ) : ∀ (cs : List ℕ) (ρ X : ℝ) (x j : ℕ), 0 ≤ ρ → 0 ≤ X →
    (x : ℝ) ≤ 2 ^ P * X → (∀ i (h : i < cs.length), (cs[i] : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ i) →
    j < 2 ^ cs.length → (geo (fl P) x cs j : ℝ) ≤ 2 ^ P * (X * ρ ^ j)
  | [], ρ, X, x, j, _, _, hx, _, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simpa [geo] using hx
  | c :: cs, ρ, X, x, j, hρ, hX, hx, hc, hj => by
    rw [geo]
    have hc0 : (c : ℝ) ≤ 2 ^ P * ρ := by
      have := hc 0 (by simp); rwa [List.getElem_cons_zero, pow_zero, pow_one] at this
    have IH := geo_le P cs (ρ ^ 2) (X * ρ ^ (j % 2)) (if j % 2 = 1 then fl P x c else x) (j / 2)
      (by positivity) (by positivity) ?_ ?_ ?_
    · calc _ ≤ 2 ^ P * (X * ρ ^ (j % 2) * (ρ ^ 2) ^ (j / 2)) := IH
        _ = 2 ^ P * (X * ρ ^ j) := by rw [mul_assoc X, pow_mod_two]
    · split
      · rename_i h; rw [h, pow_one]; exact fl_le_mul hX hρ hx hc0
      · rw [show j % 2 = 0 by omega, pow_zero, mul_one]; exact hx
    · intro i hi
      have := hc (i + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at this
      rwa [← pow_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring]
    · simp only [List.length_cons, pow_succ] at hj; omega

/-- The upper scalar of a base lane is above `2^P · X · ρ^j`. -/
theorem le_geo (P : ℕ) : ∀ (cs : List ℕ) (ρ X : ℝ) (x j : ℕ), 0 ≤ ρ → 0 ≤ X →
    2 ^ P * X ≤ (x : ℝ) → (∀ i (h : i < cs.length), 2 ^ P * ρ ^ 2 ^ i ≤ (cs[i] : ℝ)) →
    j < 2 ^ cs.length → 2 ^ P * (X * ρ ^ j) ≤ (geo (cl P) x cs j : ℝ)
  | [], ρ, X, x, j, _, _, hx, _, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simpa [geo] using hx
  | c :: cs, ρ, X, x, j, hρ, hX, hx, hc, hj => by
    rw [geo]
    have hc0 : 2 ^ P * ρ ≤ (c : ℝ) := by
      have := hc 0 (by simp); rwa [List.getElem_cons_zero, pow_zero, pow_one] at this
    have IH := le_geo P cs (ρ ^ 2) (X * ρ ^ (j % 2)) (if j % 2 = 1 then cl P x c else x) (j / 2)
      (by positivity) (by positivity) ?_ ?_ ?_
    · calc 2 ^ P * (X * ρ ^ j) = 2 ^ P * (X * ρ ^ (j % 2) * (ρ ^ 2) ^ (j / 2)) := by
            rw [mul_assoc X, pow_mod_two]
        _ ≤ _ := IH
    · split
      · rename_i h; rw [h, pow_one]; exact mul_le_cl hX hρ hx hc0
      · rw [show j % 2 = 0 by omega, pow_zero, mul_one]; exact hx
    · intro i hi
      have := hc (i + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at this
      rwa [← pow_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring]
    · simp only [List.length_cons, pow_succ] at hj; omega

theorem chain_le (P r : ℕ) {R : ℝ} (hR : 0 ≤ R) (hr : (r : ℝ) ≤ 2 ^ P * R) :
    ∀ (b a : ℕ) (A : ℝ), 0 ≤ A → (a : ℝ) ≤ 2 ^ P * A →
      (chain (fl P) r b a : ℝ) ≤ 2 ^ P * (A * R ^ b)
  | 0, a, A, _, ha => by simpa [chain] using ha
  | b + 1, a, A, hA, ha => by
    have := chain_le P r hR hr b (fl P a r) (A * R) (by positivity) (fl_le_mul hA hR ha hr)
    rw [chain_succ]; calc _ ≤ _ := this
      _ = _ := by ring

theorem le_chain (P r : ℕ) {R : ℝ} (hR : 0 ≤ R) (hr : 2 ^ P * R ≤ (r : ℝ)) :
    ∀ (b a : ℕ) (A : ℝ), 0 ≤ A → 2 ^ P * A ≤ (a : ℝ) →
      2 ^ P * (A * R ^ b) ≤ (chain (cl P) r b a : ℝ)
  | 0, a, A, _, ha => by simpa [chain] using ha
  | b + 1, a, A, hA, ha => by
    have := le_chain P r hR hr b (cl P a r) (A * R) (by positivity) (mul_le_cl hA hR ha hr)
    rw [chain_succ]; calc _ = 2 ^ P * (A * R * R ^ b) := by ring
      _ ≤ _ := this

open FloatLib.Numerics.Packed in
/-- The lanes of a check enclose `2^P · A · ρ^(b·2^L + j)`. -/
theorem blk_enc {P : ℕ} {cLo cHi : List ℕ} {aLo aHi rLo rHi b j : ℕ} {ρ A : ℝ} (hρ : 0 ≤ ρ)
    (hA : 0 ≤ A) (hlen : cLo.length = cHi.length) (hj : j < 2 ^ cLo.length)
    (hcl : ∀ i (h : i < cLo.length), (cLo[i] : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ i)
    (hch : ∀ i (h : i < cHi.length), 2 ^ P * ρ ^ 2 ^ i ≤ (cHi[i] : ℝ))
    (haLo : (aLo : ℝ) ≤ 2 ^ P * A) (haHi : 2 ^ P * A ≤ (aHi : ℝ))
    (hrLo : (rLo : ℝ) ≤ 2 ^ P * ρ ^ 2 ^ cLo.length)
    (hrHi : 2 ^ P * ρ ^ 2 ^ cLo.length ≤ (rHi : ℝ)) :
    (blkLo P cLo aLo rLo b j : ℝ) ≤ 2 ^ P * (A * ρ ^ (b * 2 ^ cLo.length + j)) ∧
      2 ^ P * (A * ρ ^ (b * 2 ^ cLo.length + j)) ≤ (blkHi P cHi aHi rHi b j : ℝ) := by
  have hP : (2 : ℝ) ^ P = ((pow2 P : ℕ) : ℝ) := by rw [pow2_eq]; push_cast; ring
  have hR : (0 : ℝ) ≤ ρ ^ 2 ^ cLo.length := by positivity
  have hρj : (ρ ^ 2 ^ cLo.length) ^ b * ρ ^ j = ρ ^ (b * 2 ^ cLo.length + j) := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm]
  constructor
  · have g := geo_le P cLo ρ 1 (pow2 P) j hρ zero_le_one (by rw [hP, mul_one]) hcl hj
    have c := chain_le P rLo hR hrLo b aLo A hA haLo
    have := fl_le_mul (by positivity) (by positivity) g c
    unfold blkLo; calc _ ≤ _ := this
      _ = _ := by rw [← hρj]; ring
  · have g := le_geo P cHi ρ 1 (pow2 P) j hρ zero_le_one (by rw [hP, mul_one]) hch (hlen ▸ hj)
    have c := le_chain P rHi hR hrHi b aHi A hA haHi
    have := mul_le_cl (by positivity) (by positivity) g c
    unfold blkHi; calc _ = _ := by rw [← hρj]; ring
      _ ≤ _ := this

/-! ## Constants by squaring -/



theorem le_sqUp (Q : ℕ) : ∀ (n x : ℕ) (C : ℝ), 0 ≤ C → 2 ^ Q * C ≤ x →
    2 ^ Q * C ^ 2 ^ n ≤ (sqUp Q n x : ℝ)
  | 0, x, C, _, h => by simpa [sqUp] using h
  | n + 1, x, C, hC, h => by
    have := le_sqUp Q n (cl Q x x) (C ^ 2) (by positivity)
      (by have := mul_le_cl hC hC h h; rwa [← sq] at this)
    rw [sqUp, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, pow_mul]; exact this

theorem sqDn_le (Q : ℕ) : ∀ (n x : ℕ) (C : ℝ), 0 ≤ C → (x : ℝ) ≤ 2 ^ Q * C →
    (sqDn Q n x : ℝ) ≤ 2 ^ Q * C ^ 2 ^ n
  | 0, x, C, _, h => by simpa [sqDn] using h
  | n + 1, x, C, hC, h => by
    have := sqDn_le Q n (fl Q x x) (C ^ 2) (by positivity)
      (by have := fl_le_mul hC hC h h; rwa [← sq] at this)
    rw [sqDn, show 2 ^ (n + 1) = 2 * 2 ^ n by ring, pow_mul]; exact this

theorem rpow_two_pow_inv {C : ℝ} (hC : 0 ≤ C) (s : ℕ) : (C ^ 2 ^ s) ^ ((1 : ℝ) / 2 ^ s) = C := by
  have := Real.pow_rpow_inv_natCast hC (n := 2 ^ s) (by positivity)
  simpa [one_div] using this

/-- A lower scaled bound on `β^(1/2^s)` from squarings with `Q ≥ P` fraction bits. -/
theorem le_of_sqUp {P Q s c : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hQ : P ≤ Q)
    (h : (sqUp Q s (c * 2 ^ (Q - P)) : ℝ) ≤ 2 ^ Q * β) :
    (c : ℝ) ≤ 2 ^ P * β ^ ((1 : ℝ) / 2 ^ s) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  set C : ℝ := c / 2 ^ P
  have hC : 0 ≤ C := by positivity
  have hQP : (2 : ℝ) ^ Q * C = ((c * 2 ^ (Q - P) : ℕ) : ℝ) := by
    push_cast
    rw [show (2 : ℝ) ^ Q = 2 ^ P * 2 ^ (Q - P) by rw [← pow_add]; congr 1; omega]
    simp only [C]; field_simp
  have h1 := le_sqUp Q s _ C hC hQP.le
  have h2 : C ^ 2 ^ s ≤ β := by
    have := h1.trans h; exact le_of_mul_le_mul_left this (by positivity)
  have h3 : C ≤ β ^ ((1 : ℝ) / 2 ^ s) := by
    rw [← rpow_two_pow_inv hC s]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  calc (c : ℝ) = 2 ^ P * C := by simp only [C]; field_simp
    _ ≤ _ := by gcongr

/-- An upper scaled bound on `β^(1/2^s)` from squarings with `Q ≥ P` fraction bits. -/
theorem ge_of_sqDn {P Q s c : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hQ : P ≤ Q)
    (h : 2 ^ Q * β ≤ (sqDn Q s (c * 2 ^ (Q - P)) : ℝ)) :
    2 ^ P * β ^ ((1 : ℝ) / 2 ^ s) ≤ (c : ℝ) := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  set C : ℝ := c / 2 ^ P
  have hC : 0 ≤ C := by positivity
  have hQP : ((c * 2 ^ (Q - P) : ℕ) : ℝ) = (2 : ℝ) ^ Q * C := by
    push_cast
    rw [show (2 : ℝ) ^ Q = 2 ^ P * 2 ^ (Q - P) by rw [← pow_add]; congr 1; omega]
    simp only [C]; field_simp
  have h1 := sqDn_le Q s _ C hC hQP.le
  have h2 : β ≤ C ^ 2 ^ s := by
    have := h.trans h1; exact le_of_mul_le_mul_left this (by positivity)
  have h3 : β ^ ((1 : ℝ) / 2 ^ s) ≤ C := by
    rw [← rpow_two_pow_inv hC s]
    exact Real.rpow_le_rpow hβ h2 (by positivity)
  calc 2 ^ P * β ^ ((1 : ℝ) / 2 ^ s) ≤ 2 ^ P * C := by gcongr
    _ = c := by simp only [C]; field_simp


/-- The base of `encOK`. -/
noncomputable def encBase (up : Bool) : ℝ := if up then 2 else 1 / 2

theorem encBase_pos (up : Bool) : 0 < encBase up := by unfold encBase; split <;> norm_num

open FloatLib.Numerics.Packed in
theorem encOK_sound {P Q s lo hi : ℕ} {up : Bool} (h : encOK P Q up s lo hi = true) :
    (lo : ℝ) ≤ 2 ^ P * encBase up ^ ((1 : ℝ) / 2 ^ s) ∧
      2 ^ P * encBase up ^ ((1 : ℝ) / 2 ^ s) ≤ (hi : ℝ) := by
  simp only [encOK, Bool.and_eq_true, Nat.ble_eq, pow2_eq] at h
  obtain ⟨⟨⟨hPQ, hQ⟩, h1⟩, h2⟩ := h
  have hT : (((if up then 2 ^ (Q + 1) else 2 ^ (Q - 1) : ℕ)) : ℝ) = 2 ^ Q * encBase up := by
    unfold encBase
    split
    · push_cast; ring
    · push_cast
      rw [show (2 : ℝ) ^ Q = 2 ^ (Q - 1) * 2 by rw [← pow_succ]; congr 1; omega]; ring
  constructor
  · apply le_of_sqUp (encBase_pos up).le hPQ
    rw [← hT]; exact_mod_cast h1
  · apply ge_of_sqDn (encBase_pos up).le hPQ
    rw [← hT]; exact_mod_cast h2


theorem rpow_pow_two_pow {β : ℝ} (hβ : 0 ≤ β) {s0 i : ℕ} (hi : i ≤ s0) :
    (β ^ ((1 : ℝ) / 2 ^ s0)) ^ 2 ^ i = β ^ ((1 : ℝ) / 2 ^ (s0 - i)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
  congr 1
  push_cast
  rw [show (2 : ℝ) ^ s0 = 2 ^ (s0 - i) * 2 ^ i by rw [← pow_add]; congr 1; omega]
  field_simp

theorem encListOK_sound {P Q : ℕ} {up : Bool} {s0 : ℕ} : ∀ (i0 : ℕ) (cs ds : List ℕ),
    encListOK P Q up s0 i0 cs ds = true →
    cs.length = ds.length ∧ ∀ i (h : i < cs.length) (h' : i < ds.length),
      (cs[i] : ℝ) ≤ 2 ^ P * (encBase up ^ ((1 : ℝ) / 2 ^ s0)) ^ 2 ^ (i0 + i) ∧
      2 ^ P * (encBase up ^ ((1 : ℝ) / 2 ^ s0)) ^ 2 ^ (i0 + i) ≤ (ds[i] : ℝ)
  | i0, c :: cs, d :: ds, h => by
    simp only [encListOK, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hi, he⟩, hr⟩ := h
    obtain ⟨hl, hrest⟩ := encListOK_sound (i0 + 1) cs ds hr
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      rw [rpow_pow_two_pow (encBase_pos up).le hi]
      exact encOK_sound he
    | succ i =>
      simp only [List.getElem_cons_succ]
      have := hrest i (by simpa using h) (by simpa using h')
      rwa [show i0 + 1 + i = i0 + (i + 1) by omega] at this
  | _, [], [], _ => ⟨rfl, fun i h => absurd h (by simp)⟩
  | _, [], _ :: _, h => by simp [encListOK] at h
  | _, _ :: _, [], h => by simp [encListOK] at h

/-- **A region of a geometric check.** If the check passes and its constants enclose
`ρ = β^(1/2^s0)` (`encListOK`, `encOK`) and `A`, then for every lane `j` of block `b0 + i` that is
not excepted, `y = A·ρ^((b0+i)·2^L + j)` widened by any `b ≤ K/2^M · y` stays strictly within
half of `2^(s-P)` of one multiple of `2^(s-P)`. -/
theorem region_near {C : Cfg} {Q : ℕ} {up : Bool} {s0 : ℕ} {cLo cHi : List ℕ}
    {aLo aHi rLo rHi b0 nb : ℕ} {exc : List (ℕ × ℕ)} {A : ℝ}
    (hchk : check C cLo cHi aLo aHi rLo rHi exc b0 nb = true)
    (hcs : encListOK C.P Q up s0 0 cLo cHi = true)
    (hR : encOK C.P Q up (s0 - cLo.length) rLo rHi = true) (hL : cLo.length ≤ s0)
    (hs : 1 ≤ C.s) (hA0 : 0 ≤ A) (haLo : (aLo : ℝ) ≤ 2 ^ C.P * A)
    (haHi : 2 ^ C.P * A ≤ (aHi : ℝ)) {i j : ℕ} (hi : i < nb) (hj : j < 2 ^ cLo.length)
    (hexc : j ∉ excAt exc (b0 + i)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ C.K / 2 ^ C.M *
      (A * (encBase up ^ ((1 : ℝ) / 2 ^ s0)) ^ ((b0 + i) * 2 ^ cLo.length + j))) :
    ∃ N : ℕ, ∀ z : ℝ,
      (z = A * (encBase up ^ ((1 : ℝ) / 2 ^ s0)) ^ ((b0 + i) * 2 ^ cLo.length + j) - b ∨
        z = A * (encBase up ^ ((1 : ℝ) / 2 ^ s0)) ^ ((b0 + i) * 2 ^ cLo.length + j) + b) →
      |z - N * 2 ^ ((C.s : ℤ) - C.P)| < 2 ^ ((C.s : ℤ) - C.P) / 2 := by
  set ρ := encBase up ^ ((1 : ℝ) / 2 ^ s0)
  have hρ : 0 ≤ ρ := by have := encBase_pos up; positivity
  obtain ⟨hlen, hc⟩ := encListOK_sound 0 cLo cHi hcs
  have hrr := encOK_sound hR
  rw [← rpow_pow_two_pow (encBase_pos up).le hL] at hrr
  obtain ⟨e1, e2⟩ := blk_enc (b := b0 + i) hρ hA0 hlen hj
    (fun k hk => by have := (hc k hk (hlen ▸ hk)).1; rwa [Nat.zero_add] at this)
    (fun k hk => by have := (hc k (hlen ▸ hk) hk).2; rwa [Nat.zero_add] at this)
    haLo haHi hrr.1 hrr.2
  have hsep := check_sound hchk i hi j hj hexc
  refine ⟨sepN C.s (blkHi C.P cHi aHi rHi (b0 + i) j)
    (cl C.M (blkHi C.P cHi aHi rHi (b0 + i) j) C.K), fun z hz => ?_⟩
  refine sep_near hsep hs (y := A * ρ ^ ((b0 + i) * 2 ^ cLo.length + j)) e1 e2 hb0 ?_ hz
  have hM : (0 : ℝ) < 2 ^ C.M := by positivity
  calc 2 ^ C.P * b ≤ 2 ^ C.P * (C.K / 2 ^ C.M * (A * ρ ^ ((b0 + i) * 2 ^ cLo.length + j))) := by
        gcongr
    _ = (2 ^ C.P * (A * ρ ^ ((b0 + i) * 2 ^ cLo.length + j))) * C.K / 2 ^ C.M := by ring
    _ ≤ (blkHi C.P cHi aHi rHi (b0 + i) j : ℝ) * C.K / 2 ^ C.M := by gcongr
    _ ≤ _ := le_cl _ _ _

/-! ## Regions -/

/-- The constant `A` of a region. -/
noncomputable def _root_.Mathri.LaneGeo.Region.A (R : Region) : ℝ :=
  match R.sa with
  | some sa => encBase R.up ^ ((1 : ℝ) / 2 ^ sa)
  | none => 1

/-- The ratio `ρ` of a region. -/
noncomputable def _root_.Mathri.LaneGeo.Region.ρ (R : Region) : ℝ := encBase R.up ^ ((1 : ℝ) / 2 ^ R.s0)

theorem _root_.Mathri.LaneGeo.Region.ρ_nonneg (R : Region) : 0 ≤ R.ρ := by
  have := encBase_pos R.up; unfold Region.ρ; positivity

theorem _root_.Mathri.LaneGeo.Region.A_nonneg (R : Region) : 0 ≤ R.A := by
  have := encBase_pos R.up; unfold Region.A; split <;> positivity

open FloatLib.Numerics.Packed in
theorem _root_.Mathri.LaneGeo.Region.a_enc {R : Region} (h : R.aOK = true) :
    (R.aLo : ℝ) ≤ 2 ^ R.C.P * R.A ∧ 2 ^ R.C.P * R.A ≤ (R.aHi : ℝ) := by
  unfold Region.aOK at h; unfold Region.A
  split at h
  · rename_i sa hsa; rw [hsa]; exact encOK_sound h
  · rename_i hsa
    simp only [Bool.and_eq_true] at h
    rw [hsa, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2, pow2_eq]; push_cast; simp

/-- The lanes of a region enclose `2^P·A·ρ^j`. -/
theorem _root_.Mathri.LaneGeo.Region.enc {R : Region} (h : R.OK) (j : ℕ) :
    (blkLo R.C.P R.cLo R.aLo R.rLo (j / 2 ^ R.cLo.length) (j % 2 ^ R.cLo.length) : ℝ) ≤
        2 ^ R.C.P * (R.A * R.ρ ^ j) ∧
      2 ^ R.C.P * (R.A * R.ρ ^ j) ≤
        (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ R.cLo.length) (j % 2 ^ R.cLo.length) : ℝ) := by
  obtain ⟨hlen, hc⟩ := encListOK_sound 0 R.cLo R.cHi h.cs
  have hrr := encOK_sound h.r
  rw [← rpow_pow_two_pow (encBase_pos R.up).le h.len] at hrr
  have ha := Region.a_enc h.a
  have := blk_enc (b := j / 2 ^ R.cLo.length) (j := j % 2 ^ R.cLo.length) R.ρ_nonneg R.A_nonneg hlen
    (Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun k hk => by have := (hc k hk (hlen ▸ hk)).1; rwa [Nat.zero_add] at this)
    (fun k hk => by have := (hc k (hlen ▸ hk) hk).2; rwa [Nat.zero_add] at this)
    ha.1 ha.2 hrr.1 hrr.2
  rwa [Nat.div_add_mod'] at this

/-- **The lanes of a region**: for every `j` of the region whose lane is not excepted,
`y = A·ρ^j` widened by any `b ≤ K/2^M·y` stays strictly within half of `2^(s-P)` of one multiple
of `2^(s-P)`. -/
theorem _root_.Mathri.LaneGeo.Region.near {R : Region} (h : R.OK) {j : ℕ} (hj : j < R.nb * 2 ^ R.cLo.length)
    (hexc : (j / 2 ^ R.cLo.length, j % 2 ^ R.cLo.length) ∉ R.exc) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ R.C.K / 2 ^ R.C.M * (R.A * R.ρ ^ j)) :
    ∃ N : ℕ, ∀ z : ℝ, (z = R.A * R.ρ ^ j - b ∨ z = R.A * R.ρ ^ j + b) →
      |z - N * 2 ^ ((R.C.s : ℤ) - R.C.P)| < 2 ^ ((R.C.s : ℤ) - R.C.P) / 2 := by
  set L := R.cLo.length
  have hblk : j / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcov := h.cover
  unfold Region.covers at hcov
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq] at hcov
  obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
  have hchk := h.parts p hp
  obtain ⟨e1, e2⟩ := Region.enc h j
  have hsep := check_sound hchk (j / 2 ^ L - p.1) (by omega) (j % 2 ^ L)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
  rw [Nat.add_sub_cancel' hp1] at hsep
  refine ⟨sepN R.C.s (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ L) (j % 2 ^ L))
    (cl R.C.M (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ L) (j % 2 ^ L)) R.C.K), fun z hz => ?_⟩
  refine sep_near hsep h.s1 e1 e2 hb0 ?_ hz
  have hM : (0 : ℝ) < 2 ^ R.C.M := by positivity
  calc 2 ^ R.C.P * b ≤ 2 ^ R.C.P * (R.C.K / 2 ^ R.C.M * (R.A * R.ρ ^ j)) := by gcongr
    _ = (2 ^ R.C.P * (R.A * R.ρ ^ j)) * R.C.K / 2 ^ R.C.M := by ring
    _ ≤ (blkHi R.C.P R.cHi R.aHi R.rHi (j / 2 ^ L) (j % 2 ^ L) : ℝ) * R.C.K / 2 ^ R.C.M := by
        gcongr
    _ ≤ _ := le_cl _ _ _

end Mathri.F32
