/-
The words of the binary64 `rsqrt_cr` Newton step as integers: for `M ∈ [2^52, 2^54)` and `R0`
within `13·2^-54` of `F = 2^80/√M` (`Newton`), `rsWk` is `wK M R0` (`wk_toInt`), and the side
`rsSel` with the point `b = R0 + n` places `F`: `b = F` (`0`), `b < F < b + 1` (`1`) or
`b - 1 < F < b` (`-1`) (`sel_spec`).
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.Rsqrt.F64.CR.Newton

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64

/-- A signed value in range is its own `bmod 2^64`. -/
private theorem bm {t : ℤ} (h1 : -2 ^ 63 ≤ t) (h2 : t < 2 ^ 63) : t.bmod (2 ^ 64) = t :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- The two words of `M·R²` modulo `2^128` are `D` modulo `2^128`. -/
private theorem mrr_int {M R : ℕ} (hM : M < 2 ^ 55) (hR : R < 2 ^ 55) :
    ((mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))).toNat : ℤ) * 2 ^ 64 +
      (mulLo (BitVec.ofNat 64 M) (sqLo (BitVec.ofNat 64 R))).toNat = dD M R % 2 ^ 128 := by
  have h := mrr_spec M R (by omega) (by omega)
  have hX : ((M * R * R % 2 ^ 128 : ℕ) : ℤ) = dD M R % 2 ^ 128 := by
    unfold dD
    rw [Int.natCast_mod]; push_cast
    rw [show (M : ℤ) * (R : ℤ) ^ 2 = M * R * R by ring]
    generalize (M : ℤ) * R * R = X
    omega
  rw [← hX]; exact_mod_cast h

/-- The high word of `M·R²` modulo `2^128`, read as signed, is `⌊D/2^64⌋` when `|D| < 2^127`. -/
private theorem hi_toInt {M R : ℕ} (hM : M < 2 ^ 55) (hR : R < 2 ^ 55) (hD : |dD M R| < 2 ^ 127) :
    (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))).toInt =
      dD M R / 2 ^ 64 := by
  have h' := mrr_int (M := M) (R := R) hM hR
  generalize (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))) = hi at h' ⊢
  generalize (mulLo (BitVec.ofNat 64 M) (sqLo (BitVec.ofNat 64 R))) = lo at h'
  have hl := lo.isLt
  have hD' := abs_lt.1 hD
  have hH := hi.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with hc <;> push_cast <;> omega

/-- `|D| < 2^111` as an integer. -/
private theorem dD_lt' {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) : |dD M R| < 2 ^ 111 := by
  have := dD_lt h1 h2 hR
  exact_mod_cast this

/-- **`rsWk` is `wK`.** -/
theorem wk_toInt {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) :
    (rsWk (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)).toInt = wK M R := by
  have hRl := r_lt h1 h2 hR
  have hD := dD_lt' h1 h2 hR
  have hP := prod_lt h1 h2 hR
  have hhi := hi_toInt (M := M) (R := R) (by omega) (by omega) (lt_trans hD (by norm_num))
  have hq : (asr (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))) 16).toInt =
      dD M R / 2 ^ 80 := by
    rw [asr_toInt _ (by norm_num), hhi]; omega
  have ha : (BitVec.ofNat 64 R >>> 23).toInt = ((R / 2 ^ 23 : ℕ) : ℤ) := by
    rw [BitVec.toInt_ushiftRight, ite_eq_right (by norm_num), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have hPw : ((BitVec.ofNat 64 R >>> 23) *
      asr (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))) 16).toInt =
      ((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80) := by
    rw [BitVec.toInt_mul, ha, hq]
    have := abs_le.1 hP
    exact bm (t := ((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80)) (by omega) (by omega)
  unfold rsWk wK
  rw [BitVec.toInt_sub, asr_toInt _ (by norm_num), hPw]
  have h0 : (0#64).toInt = 0 := rfl
  rw [h0]
  generalize ((R / 2 ^ 23 : ℕ) : ℤ) * (dD M R / 2 ^ 80) = p at hP ⊢
  have := abs_le.1 hP
  rw [bm (t := 0 - p / 2 ^ 28) (by omega) (by omega)]; ring

/-- **`rsSide` is the sign of `b - F`** (`0`, `-1` above, `1` below), from `D = M·b² - 2^160`. -/
theorem side_word {M b : ℕ} (hM : M < 2 ^ 55) (hb : b < 2 ^ 55) (hD : |dD M b| < 2 ^ 127) :
    rsSide (BitVec.ofNat 64 M) (BitVec.ofNat 64 b) =
      if dD M b = 0 then 0#64 else if 0 < dD M b then 0xffffffffffffffff#64 else 1#64 := by
  have h' := mrr_int (M := M) (R := b) hM hb
  unfold rsSide
  generalize (mulHi (BitVec.ofNat 64 M) (sqHi (BitVec.ofNat 64 b)) (sqLo (BitVec.ofNat 64 b))) = hi at h' ⊢
  generalize (mulLo (BitVec.ofNat 64 M) (sqLo (BitVec.ofNat 64 b))) = lo at h' ⊢
  have hl := lo.isLt
  have hH := hi.isLt
  have hD' := abs_lt.1 hD
  have hor : (hi ||| lo) = 0#64 ↔ hi.toNat = 0 ∧ lo.toNat = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_or, show (0#64).toNat = 0 from rfl, Nat.or_eq_zero_iff]
  have h63 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  rw [h63]
  by_cases h0 : dD M b = 0
  · simp only [hor.2 (by omega), h0, ↓reduceIte]
  · have hn : ¬ (hi ||| lo) = 0#64 := fun h => h0 (by have := hor.1 h; omega)
    by_cases hp : 0 < dD M b
    · have : hi.toNat < 2 ^ 63 := by omega
      simp only [hn, h0, hp, this, ↓reduceIte]
    · have : ¬ hi.toNat < 2 ^ 63 := by omega
      simp only [hn, h0, hp, this, ↓reduceIte]

/-- The cold test on a word of signed value `t`. -/
private theorem cold_iff (x : BitVec 64) {t : ℤ} (h : x.toInt = t) (h1 : -2 ^ 30 ≤ t) (h2 : t < 2 ^ 30) :
    (x + 256#64).toNat < (512#64).toNat ↔ (-256 ≤ t ∧ t < 256) := by
  have hc := BitVec.toInt_eq_toNat_cond x
  have hl := x.isLt
  rw [BitVec.toNat_add]
  show (x.toNat + 256) % 2 ^ 64 < 512 ↔ _
  split_ifs at hc <;> omega

/-- The sign test on a word of signed value `t`. -/
private theorem sgn_iff (x : BitVec 64) {t : ℤ} (h : x.toInt = t) :
    x.toNat < (0x8000000000000000#64).toNat ↔ 0 ≤ t := by
  have hc := BitVec.toInt_eq_toNat_cond x
  have hl := x.isLt
  show x.toNat < 2 ^ 63 ↔ _
  split_ifs at hc <;> omega

/-- `|F - R| ≤ 13`. -/
private theorem fr13 {F R : ℝ} (hF2 : F ≤ 2 ^ 54) (hR : |R - F| ≤ 13 / 2 ^ 54 * F) : |F - R| ≤ 13 := by
  rw [abs_sub_comm]; refine hR.trans ?_; linarith only [hF2]

/-- `n` is small. -/
private theorem n_small {F R n : ℝ} (h13 : |F - R| ≤ 13) (h : |(F - R) * 2 ^ 30 - n * 2 ^ 30| < 2 ^ 30) :
    |n| < 14 := by
  rw [abs_lt] at h ⊢; rw [abs_le] at h13
  constructor <;> linarith only [h.1, h.2, h13.1, h13.2]

/-- `b = R + n` within `1` of `F`. -/
private theorem b_near {F R n : ℝ} (h : |(F - R) * 2 ^ 30 - n * 2 ^ 30| < 2 ^ 30) : |R + n - F| < 1 := by
  rw [abs_lt] at h ⊢; constructor <;> linarith only [h.1, h.2]

/-- **The point `b = R0 + n` and the side**: `b` is within `1` of `F`, and the side `rsSel` is `0`
at `b = F`, `1` for `b < F` and `-1` for `F < b`. -/
theorem sel_spec {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 54)
    (hR : |(R : ℝ) - bigF M| ≤ 13 / 2 ^ 54 * bigF M) :
    ∃ b : ℕ, (BitVec.ofNat 64 R + rsN (rsWk (BitVec.ofNat 64 M) (BitVec.ofNat 64 R))).toNat = b ∧
      |(b : ℝ) - bigF M| < 1 ∧
      ((rsSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) = 0#64 ∧ (b : ℝ) = bigF M) ∨
        (rsSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) = 1#64 ∧ (b : ℝ) < bigF M) ∨
        (rsSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) = 0xffffffffffffffff#64 ∧ bigF M < b)) := by
  have hRl := r_lt h1 h2 hR
  obtain ⟨hF1, hF2⟩ := bigF_bounds h1 h2
  have hw := wk_toInt h1 h2 hR
  have hnear := wK_near h1 h2 hR
  obtain ⟨hf1, hf2, hnb, hpos, hneg, -⟩ := stage hnear
  have h13 := fr13 hF2 hR
  clear hnear
  generalize hFd : bigF M = F at *
  generalize wK M R = wk at *
  generalize hn : (wk + 2 ^ 29) / 2 ^ 30 = n at *
  -- `|n| ≤ 13`, `|wk| < 2^35`
  have hns := n_small h13 hnb
  have hn13 : -13 ≤ n ∧ n ≤ 13 := by
    have := abs_lt.1 hns
    have e1 : (-14 : ℤ) < n := by exact_mod_cast this.1
    have e2 : n < (14 : ℤ) := by exact_mod_cast this.2
    omega
  have hwk : -2 ^ 35 < wk ∧ wk < 2 ^ 35 := by omega
  set Wk := rsWk (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)
  have hc29 : (0x20000000#64).toInt = 2 ^ 29 := rfl
  have hN : (rsN Wk).toInt = n := by
    unfold rsN
    rw [asr_toInt _ (by norm_num), BitVec.toInt_add, hw, hc29,
      bm (t := wk + 2 ^ 29) (by omega) (by omega), hn]
  have hsh : (rsN Wk <<< 30).toInt = n * 2 ^ 30 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul, BitVec.toInt_twoPow, hN]
    norm_num
    exact bm (t := n * 2 ^ 30) (by omega) (by omega)
  have hF : (Wk - (rsN Wk <<< 30)).toInt = wk - n * 2 ^ 30 := by
    rw [BitVec.toInt_sub, hw, hsh, bm (t := wk - n * 2 ^ 30) (by omega) (by omega)]
  -- `b`
  have hR53 : 2 ^ 53 - 13 ≤ (R : ℤ) := by
    have : (2 : ℝ) ^ 53 - 13 ≤ R := by have := abs_le.1 h13; linarith only [this.2, hF1]
    exact_mod_cast this
  have hbw : (BitVec.ofNat 64 R + rsN Wk).toNat = ((R : ℤ) + n).toNat := by
    have hc := BitVec.toInt_eq_toNat_cond (rsN Wk)
    have hlt := (rsN Wk).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : R < 2 ^ 64)]
    rw [hN] at hc
    split_ifs at hc <;> omega
  set b := ((R : ℤ) + n).toNat with hb
  have hbr : (b : ℝ) = R + n := by
    have : (b : ℤ) = R + n := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hbF : |(b : ℝ) - F| < 1 := by rw [hbr]; exact b_near hnb
  refine ⟨b, hbw, hbF, ?_⟩
  have hfrl : -2 ^ 30 ≤ wk - n * 2 ^ 30 := by omega
  have hfrh : wk - n * 2 ^ 30 < 2 ^ 30 := by omega
  unfold rsSel
  by_cases hc : -256 ≤ wk - n * 2 ^ 30 ∧ wk - n * 2 ^ 30 < 256
  · rw [ite_eq_left ((cold_iff _ hF hfrl hfrh).2 hc)]
    have hbv : BitVec.ofNat 64 R + rsN Wk = BitVec.ofNat 64 b := by
      apply BitVec.eq_of_toNat_eq
      rw [hbw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hbv]
    obtain ⟨hD, hlt, heq⟩ := side h1 h2 (hFd ▸ hbF)
    rw [hFd] at hlt heq
    rw [side_word (by omega) (by omega) (lt_trans hD (by norm_num))]
    by_cases h0 : dD M b = 0
    · simp only [h0, ↓reduceIte]; exact Or.inl ⟨trivial, heq.1 h0⟩
    · by_cases hp : 0 < dD M b
      · simp only [h0, hp, ↓reduceIte]
        refine Or.inr (Or.inr ⟨trivial, ?_⟩)
        rcases lt_trichotomy (b : ℝ) F with h | h | h
        · exact absurd (hlt.2 h) (by omega)
        · exact absurd (heq.2 h) h0
        · exact h
      · simp only [h0, hp, ↓reduceIte]
        exact Or.inr (Or.inl ⟨trivial, hlt.1 (by omega)⟩)
  · rw [ite_eq_right (fun h => hc ((cold_iff _ hF hfrl hfrh).1 h))]
    have hbF' : ((wk - n * 2 ^ 30 : ℤ) : ℝ) = wk - (n : ℝ) * 2 ^ 30 := by push_cast; ring
    by_cases hs : 0 ≤ wk - n * 2 ^ 30
    · rw [ite_eq_left ((sgn_iff _ hF).2 hs)]
      have := hpos (by omega)
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [hbr]; linarith only [this]
    · rw [ite_eq_right (fun h => hs ((sgn_iff _ hF).1 h))]
      have := hneg (by omega)
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [hbr]; linarith only [this]

end Mathri.Rsqrt.F64
