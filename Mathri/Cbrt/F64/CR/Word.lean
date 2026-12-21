/-
The words of the binary64 `cbrt_cr` Newton step as integers: for `M ∈ [2^52, 2^55)`, `R0` within
`32` of `B = ∛(M·2^107)` (`Newton`) and the word `Wq` of `qd ≈ 2^106/(3·R0²)`, `cbWk` is
`-⌊⌊D/2^82⌋·Qs / 2^sh⌋` (`wk_toInt`), and the side `cbSel` with the point `b = R0 + n` places `B`:
`b = B` (`0`), `b < B < b + 1` (`1`) or `b - 1 < B < b` (`-1`) (`sel_spec`).
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.Cbrt.F64.CR.Newton

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64

/-- A signed value in range is its own `bmod 2^64`. -/
private theorem bm {t : ℤ} (h1 : -2 ^ 63 ≤ t) (h2 : t < 2 ^ 63) : t.bmod (2 ^ 64) = t :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

private theorem sub_words (a H L : ℕ) (hm2 : a < 2 ^ 21) (_hH : H < 2 ^ 64) (hl : L < 2 ^ 64) :
    ((((2 ^ 64 - a * 2 ^ 43 + H) % 2 ^ 64 : ℕ) : ℤ)) * 2 ^ 64 + (L : ℤ) =
      (((H : ℤ) * 2 ^ 64 + L) - (a : ℤ) * 2 ^ 107) % 2 ^ 128 := by
  omega

private theorem m107 (M : ℕ) : (M : ℤ) * 2 ^ 107 % 2 ^ 128 = ((M % 2 ^ 21 : ℕ) : ℤ) * 2 ^ 107 := by
  push_cast
  omega

private theorem cube_cast (R : ℕ) : ((R * R * R % 2 ^ 128 : ℕ) : ℤ) = ((R : ℤ) ^ 3) % 2 ^ 128 := by
  rw [Int.natCast_mod]; push_cast; ring_nf

private theorem mod_combine (X Y : ℤ) (H L a : ℤ) (h : H * 2 ^ 64 + L = X % 2 ^ 128)
    (hY : Y % 2 ^ 128 = a * 2 ^ 107) :
    ((H * 2 ^ 64 + L) - a * 2 ^ 107) % 2 ^ 128 = (X - Y) % 2 ^ 128 := by
  omega

/-- The two words `(cubeHi, lo)` are `D = R³ - M·2^107` modulo `2^128`. -/
private theorem cube_int {M R : ℕ} (hM : M < 2 ^ 55) (hR : R < 2 ^ 55) :
    ((cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)).toNat : ℤ) * 2 ^ 64 +
      (mulLo (BitVec.ofNat 64 R) (sqLo (BitVec.ofNat 64 R))).toNat = dD M R % 2 ^ 128 := by
  have h := mrr_spec R R (by omega) (by omega)
  have hm : (((BitVec.ofNat 64 M &&& 0x1fffff#64) <<< 43)).toNat = M % 2 ^ 21 * 2 ^ 43 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : M < 2 ^ 64),
      show (0x1fffff#64).toNat = 2 ^ 21 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    have : M % 2 ^ 21 < 2 ^ 21 := Nat.mod_lt _ (by norm_num)
    omega
  unfold cubeHi
  rw [BitVec.toNat_sub, hm]
  generalize (mulHi (BitVec.ofNat 64 R) (sqHi (BitVec.ofNat 64 R)) (sqLo (BitVec.ofNat 64 R))) = hi at h ⊢
  generalize (mulLo (BitVec.ofNat 64 R) (sqLo (BitVec.ofNat 64 R))) = lo at h ⊢
  have hm2 : M % 2 ^ 21 < 2 ^ 21 := Nat.mod_lt _ (by norm_num)
  rw [sub_words _ _ _ hm2 hi.isLt lo.isLt]
  have h' : (hi.toNat : ℤ) * 2 ^ 64 + (lo.toNat : ℤ) = ((R : ℤ) ^ 3) % 2 ^ 128 := by
    rw [← cube_cast, ← h]; push_cast; ring
  unfold dD
  exact mod_combine _ _ _ _ _ h' (m107 M)

/-- The high word read as signed is `⌊D/2^64⌋` when `|D| < 2^127`. -/
private theorem hi_toInt {M R : ℕ} (hM : M < 2 ^ 55) (hR : R < 2 ^ 55) (hD : |dD M R| < 2 ^ 127) :
    (cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)).toInt = dD M R / 2 ^ 64 := by
  have h' := cube_int (M := M) (R := R) hM hR
  generalize (cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)) = hi at h' ⊢
  generalize (mulLo (BitVec.ofNat 64 R) (sqLo (BitVec.ofNat 64 R))) = lo at h'
  have hl := lo.isLt
  have hD' := abs_lt.1 hD
  have hH := hi.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with hc <;> push_cast <;> omega

/-- The word of `Qs`. -/
private theorem qs_toInt {Wq : ℕ} (hW : Wq < 2 ^ 64) :
    (((BitVec.ofNat 64 Wq &&& 0xfffffffffffff#64) + 0x10000000000000#64) >>> 23).toInt =
      (((Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 : ℕ) : ℤ) := by
  have hn : (((BitVec.ofNat 64 Wq &&& 0xfffffffffffff#64) + 0x10000000000000#64) >>> 23).toNat =
      (Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hW, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
      Nat.shiftRight_eq_div_pow]
    have : Wq % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    omega
  have hlt : (Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 < 2 ^ 63 := by
    have : Wq % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    omega
  rw [BitVec.toInt_eq_toNat_cond, hn, ite_eq_left (by omega)]

private theorem ediv_bounds {p d : ℤ} (hd : 0 < d) (h1 : -2 ^ 63 < p) (h2 : p < 2 ^ 63) :
    -2 ^ 63 < p / d ∧ p / d < 2 ^ 63 := by
  have hk1 : p / d * d ≤ p := Int.ediv_mul_le _ hd.ne'
  have hk2 : p < (p / d + 1) * d := Int.lt_ediv_add_one_mul_self _ hd
  generalize p / d = q at hk1 hk2 ⊢
  constructor
  · by_contra hc; push Not at hc
    have : (q + 1) * d ≤ (q + 1) * 1 := mul_le_mul_of_nonpos_left (by omega) (by omega)
    omega
  · by_contra hc; push Not at hc
    have : q * 1 ≤ q * d := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

private theorem r_lt55 {R : ℕ} (h : (R : ℝ) < 2 ^ 54 + 32) : R < 2 ^ 55 := by
  have : (R : ℝ) < ((2 ^ 55 : ℕ) : ℝ) := by rw [Nat.cast_pow]; push_cast; linarith only [h]
  exact Nat.cast_lt.1 this

private theorem d_lt127 {d : ℤ} (h : |(d : ℝ)| < 2 ^ 115) : |d| < 2 ^ 127 := by
  have : ((|d| : ℤ) : ℝ) < ((2 ^ 127 : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_pow]; push_cast; linarith only [h]
  exact Int.cast_lt.1 this

private theorem qs_lt (Wq : ℕ) : (Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 < 2 ^ 30 := by
  have : Wq % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  omega

private theorem div_div82 (d : ℤ) : d / 2 ^ 64 / 2 ^ 18 = d / 2 ^ 82 := by
  rw [Int.ediv_ediv_of_nonneg (by norm_num)]; norm_num

private theorem bm_abs {t : ℤ} (h : |t| < 2 ^ 63) : t.bmod (2 ^ 64) = t := by
  have := abs_lt.1 h
  exact bm (by omega) (by omega)

private theorem sh_word {Wq : ℕ} (hW : Wq < 2 ^ 64) (hE1 : 1019 ≤ Wq / 2 ^ 52) (hE2 : Wq / 2 ^ 52 ≤ 1021) :
    (1046#64 - (BitVec.ofNat 64 Wq >>> 52)).toNat % 64 = 1046 - Wq / 2 ^ 52 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW,
    Nat.shiftRight_eq_div_pow, show (1046#64).toNat = 1046 from rfl]
  generalize Wq / 2 ^ 52 = E at hE1 hE2 ⊢
  omega

private theorem sh_le {E : ℕ} (hE1 : 1019 ≤ E) : 1046 - E ≤ 63 := by omega

private theorem asrv_eq (a s : BitVec 64) {k : ℕ} (hs : s.toNat % 64 = k) : asrv a s = asr a k := by
  unfold asrv asr; rw [hs]

private theorem neg_div_word {p : ℤ} {sh : ℕ} (hP : |p| < 2 ^ 63) :
    ((0#64).toInt - p / 2 ^ sh).bmod (2 ^ 64) = -(p / 2 ^ sh) := by
  have h0 : (0#64).toInt = 0 := rfl
  rw [h0]
  have := abs_lt.1 hP
  obtain ⟨hb1, hb2⟩ := ediv_bounds (d := 2 ^ sh) (by positivity) this.1 this.2
  rw [bm (t := 0 - p / 2 ^ sh) (by omega) (by omega)]; ring

/-- **`cbWk` is `-⌊⌊D/2^82⌋·Qs / 2^sh⌋`**, `Qs = ⌊(2^52 + Wq mod 2^52)/2^23⌋`, `sh = 1046 - Eq`. -/
theorem wk_toInt {M R Wq : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55)
    (hR : |(R : ℝ) - bigB M| ≤ 32) (hW : Wq < 2 ^ 64) (hE1 : 1019 ≤ Wq / 2 ^ 52)
    (hE2 : Wq / 2 ^ 52 ≤ 1021) :
    (cbWk (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) (BitVec.ofNat 64 Wq)).toInt =
      -((dD M R / 2 ^ 82 * (((Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 : ℕ) : ℤ)) / 2 ^ (1046 - Wq / 2 ^ 52)) := by
  obtain ⟨-, hRl⟩ := r_bounds h1 h2 hR
  have hRl' : R < 2 ^ 55 := r_lt55 hRl
  have hD' : |dD M R| < 2 ^ 127 := d_lt127 (dD_lt h1 h2 hR)
  have hQs : (Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 < 2 ^ 30 := qs_lt Wq
  have hP := prod_lt h1 h2 hR hQs
  have hhi := hi_toInt (M := M) (R := R) (by omega) hRl' hD'
  clear hD' hRl hR h1
  have hq : (asr (cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)) 18).toInt = dD M R / 2 ^ 82 := by
    rw [asr_toInt _ (by norm_num), hhi, div_div82]
  have hPw : (asr (cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 R)) 18 *
      (((BitVec.ofNat 64 Wq &&& 0xfffffffffffff#64) + 0x10000000000000#64) >>> 23)).toInt =
      dD M R / 2 ^ 82 * (((Wq % 2 ^ 52 + 2 ^ 52) / 2 ^ 23 : ℕ) : ℤ) := by
    rw [BitVec.toInt_mul, hq, qs_toInt hW]
    exact bm_abs hP
  unfold cbWk
  rw [asrv_eq _ _ (sh_word hW hE1 hE2), BitVec.toInt_sub, asr_toInt _ (sh_le hE1), hPw]
  exact neg_div_word hP

/-- **`cbSide` is the sign of `B - b`** (`0`, `-1` for `b > B`, `1` for `b < B`), from
`D = b³ - M·2^107`. -/
theorem side_word {M b : ℕ} (hM : M < 2 ^ 55) (hb : b < 2 ^ 55) (hD : |dD M b| < 2 ^ 127) :
    cbSide (BitVec.ofNat 64 M) (BitVec.ofNat 64 b) =
      if dD M b = 0 then 0#64 else if 0 < dD M b then 0xffffffffffffffff#64 else 1#64 := by
  have h' := cube_int (M := M) (R := b) hM hb
  unfold cbSide
  generalize (cubeHi (BitVec.ofNat 64 M) (BitVec.ofNat 64 b)) = hi at h' ⊢
  generalize (mulLo (BitVec.ofNat 64 b) (sqLo (BitVec.ofNat 64 b))) = lo at h' ⊢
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

/-- `n` is small. -/
private theorem n_small {B R n : ℝ} (h32 : |B - R| ≤ 32) (h : |(B - R) * 2 ^ 30 - n * 2 ^ 30| < 2 ^ 30) :
    |n| < 33 := by
  rw [abs_lt] at h ⊢; rw [abs_le] at h32
  constructor <;> linarith only [h.1, h.2, h32.1, h32.2]

/-- `b = R + n` within `1` of `B`. -/
private theorem b_near {B R n : ℝ} (h : |(B - R) * 2 ^ 30 - n * 2 ^ 30| < 2 ^ 30) : |R + n - B| < 1 := by
  rw [abs_lt] at h ⊢; constructor <;> linarith only [h.1, h.2]

/-- **The point `b = R0 + n` and the side**, given `Wk` as an integer `wk` within `128` of
`(B - R0)·2^30`. -/
theorem sel_spec {M R : ℕ} (h1 : 2 ^ 52 ≤ M) (h2 : M < 2 ^ 55)
    (hR : |(R : ℝ) - bigB M| ≤ 32) {Wk : BitVec 64} {wk : ℤ} (hw : Wk.toInt = wk)
    (hnear : |(wk : ℝ) - (bigB M - R) * 2 ^ 30| < 128) :
    ∃ b : ℕ, (BitVec.ofNat 64 R + cbN Wk).toNat = b ∧
      |(b : ℝ) - bigB M| < 1 ∧
      ((cbSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) Wk = 0#64 ∧ (b : ℝ) = bigB M) ∨
        (cbSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) Wk = 1#64 ∧ (b : ℝ) < bigB M) ∨
        (cbSel (BitVec.ofNat 64 M) (BitVec.ofNat 64 R) Wk = 0xffffffffffffffff#64 ∧ bigB M < b)) := by
  obtain ⟨hr1, hr2⟩ := r_bounds h1 h2 hR
  obtain ⟨hF1, hF2⟩ := bigB_bounds h1 h2
  obtain ⟨hf1, hf2, hnb, hpos, hneg⟩ := stage hnear
  have h32 : |bigB M - R| ≤ 32 := by rw [abs_sub_comm]; exact hR
  have hR55 : R < 2 ^ 55 := r_lt55 hr2
  clear hnear
  generalize hFd : bigB M = F at *
  generalize hn : (wk + 2 ^ 29) / 2 ^ 30 = n at *
  have hns := n_small h32 hnb
  have hn32 : -32 ≤ n ∧ n ≤ 32 := by
    have := abs_lt.1 hns
    have e1 : (-33 : ℤ) < n := by exact_mod_cast this.1
    have e2 : n < (33 : ℤ) := by exact_mod_cast this.2
    omega
  have hwk : -2 ^ 36 < wk ∧ wk < 2 ^ 36 := by omega
  have hc29 : (0x20000000#64).toInt = 2 ^ 29 := rfl
  have hN : (cbN Wk).toInt = n := by
    unfold cbN
    rw [asr_toInt _ (by norm_num), BitVec.toInt_add, hw, hc29,
      bm (t := wk + 2 ^ 29) (by omega) (by omega), hn]
  have hsh : (cbN Wk <<< 30).toInt = n * 2 ^ 30 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul, BitVec.toInt_twoPow, hN]
    norm_num
    exact bm (t := n * 2 ^ 30) (by omega) (by omega)
  have hF : (Wk - (cbN Wk <<< 30)).toInt = wk - n * 2 ^ 30 := by
    rw [BitVec.toInt_sub, hw, hsh, bm (t := wk - n * 2 ^ 30) (by omega) (by omega)]
  have hR53 : 2 ^ 53 - 32 ≤ (R : ℤ) := by
    have : (2 : ℝ) ^ 53 - 32 ≤ R := hr1
    exact_mod_cast this
  have hbw : (BitVec.ofNat 64 R + cbN Wk).toNat = ((R : ℤ) + n).toNat := by
    have hc := BitVec.toInt_eq_toNat_cond (cbN Wk)
    have hlt := (cbN Wk).isLt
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
  unfold cbSel
  by_cases hc : -256 ≤ wk - n * 2 ^ 30 ∧ wk - n * 2 ^ 30 < 256
  · rw [ite_eq_left ((cold_iff _ hF hfrl hfrh).2 hc)]
    have hbv : BitVec.ofNat 64 R + cbN Wk = BitVec.ofNat 64 b := by
      apply BitVec.eq_of_toNat_eq
      rw [hbw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hbv]
    obtain ⟨hD, hlt, heq⟩ := side h1 h2 (hFd ▸ hbF)
    rw [hFd] at hlt heq
    have hb55 : b < 2 ^ 55 := r_lt55 (by have := abs_lt.1 hbF; linarith only [this.2, hF2])
    rw [side_word h2 hb55 (lt_trans hD (by norm_num))]
    clear hbv hbw hc hfrl hfrh hF hsh hN hn hw hnb hpos hneg hns hn32 hwk
    by_cases h0 : dD M b = 0
    · simp only [h0, ↓reduceIte]; exact Or.inl ⟨trivial, heq.1 h0⟩
    · by_cases hp : 0 < dD M b
      · simp only [h0, hp, ↓reduceIte]
        refine Or.inr (Or.inr ⟨trivial, ?_⟩)
        rcases lt_trichotomy (b : ℝ) F with h | h | h
        · exact absurd (hlt.2 h) (not_lt.2 hp.le)
        · exact absurd (heq.2 h) h0
        · exact h
      · simp only [h0, hp, ↓reduceIte]
        exact Or.inr (Or.inl ⟨trivial, hlt.1 (lt_of_le_of_ne (not_lt.1 hp) h0)⟩)
  · rw [ite_eq_right (fun h => hc ((cold_iff _ hF hfrl hfrh).1 h))]
    by_cases hs : 0 ≤ wk - n * 2 ^ 30
    · rw [ite_eq_left ((sgn_iff _ hF).2 hs)]
      have := hpos (by omega)
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [hbr]; linarith only [this]
    · rw [ite_eq_right (fun h => hs ((sgn_iff _ hF).1 h))]
      have := hneg (by omega)
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rw [hbr]; linarith only [this]

end Mathri.Cbrt.F64
