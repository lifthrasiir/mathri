/-
The output of the accurate path of the interval binary64 powers (`paOutIn`): with `N = 2^256 + R`
and `c = 2^(ie' - 2304)`, a real `s` with `|s - N·c| < 64·c` is enclosed by the word
`paOutIn R ie'` (`Mathri.Pow.InN64`), unless that word has its top bit set: then the binary64 of
the word without it is a finite binary64 within `128·c < s/2^248` of `s` (`paOutIn_near`), which
the exact check then compares with `s`, or which is `s` under a table-maker's dilemma axiom
(`paOutIn_in`).

With the half-step counts `J± = ⌊(N ± 64)/H⌋` (`J₊`, `J₋`) of `paOut` (`H` half the grid step in units of `c`),
`J₊ = J₋` or `J₊` odd means that no grid point lies in `(N - 64, N + 64]`: `s` is strictly between
the grid points `K = ⌊J₋/2⌋` and `K + 1`, the word `K` and the next. Otherwise the grid point
`J₊/2` lies within `64·c` of `N·c`.
-/
module

public import Mathri.Pow.F64.CR.Acc
public import Mathri.Pow.F64.IN.Ends
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The output word of the interval accurate path from `R` and `ie' = ie + 2048`. -/
def paOutIn (R ie' : ℕ) : ℕ :=
  if 3072 ≤ ie' then 0x7ff0000000000000
  else if ie' < 972 then 0
  else
    let Jp := (2 ^ 256 + R + paEU) / 2 ^ 203 / 2 ^ paSh ie'
    let Jm := (2 ^ 256 + R - paEU) / 2 ^ 203 / 2 ^ paSh ie'
    let E := (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52
    if Jp ≠ Jm ∧ Jp % 2 = 0 then
      (if Jp / 2 + E < 0x7ff0000000000000 then Jp / 2 + E + 2 ^ 63 else 0x7ff0000000000000)
    else Jm / 2 + E

/-- **The interval accurate path** on `Y`, `E`. -/
def paAccInYE (D : PAccData) (W Y E : ℕ) : ℕ :=
  let Toff := paT D W Y E
  paOutIn (paExp D Toff) (Toff / 2 ^ 256)

/-- **The interval accurate path** on the word `wy` of `y`. -/
def paAccIn (D : PAccData) (W wy : ℕ) : ℕ := paAccInYE D W (paYw wy) (paEw wy)

/-! ## Words and values -/

/-- The word `M + F·2^52` of the grid point `M·2^(F-1074)`. -/
theorem paW_val {F M : ℕ} (hF : F ≤ 2045) (hM : M ≤ 2 ^ 53) (hFM : F = 0 ∨ 2 ^ 52 ≤ M)
    (hw : M + F * 2 ^ 52 < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits (M + F * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (M + F * 2 ^ 52) : Binary64) = M * (2 : ℝ) ^ ((F : ℤ) - 1074) := by
  by_cases hF4 : F ≤ 2044
  · have h := Mathri.F64.val_ofNatBits_grid false F M hM (by omega) hFM
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at h
    rw [show M + F * 2 ^ 52 = F * 2 ^ 52 + M by ring]; exact h
  · have hF5 : F = 2045 := by omega
    subst hF5
    have h := val_ofNatBits_normal false 2046 (M - 2 ^ 52) (by norm_num) (by norm_num) (by omega)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at h
    rw [show 2046 * 2 ^ 52 + (M - 2 ^ 52) = M + 2045 * 2 ^ 52 by omega,
      show 2 ^ 52 + (M - 2 ^ 52) = M by omega] at h
    refine ⟨h.1, by rw [h.2]; norm_num⟩

/-- The word just below the binade `2^(F-1074+52)`, `F ≥ 1`. -/
theorem paW_below {F : ℕ} (h1 : 1 ≤ F) (hF : F ≤ 2045) :
    Fin64 (ExecFloat.Binary.ofNatBits (2 ^ 52 - 1 + F * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (2 ^ 52 - 1 + F * 2 ^ 52) : Binary64) =
        (2 ^ 53 - 1) * ((2 : ℝ) ^ ((F : ℤ) - 1074) / 2) := by
  have h := val_ofNatBits_normal false F (2 ^ 52 - 1) (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at h
  rw [show F * 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 52 - 1 + F * 2 ^ 52 by omega] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, show (F : ℤ) - 1075 = (F : ℤ) - 1074 - 1 by ring, zpow_sub_one₀ (by norm_num)]
  push_cast; ring

/-! ## The two cases -/

/-- **No grid point near `N`**: `s` is strictly between the words `K + F·2^52` and the next. -/
private theorem paIn_step {N H K F : ℕ} {c s : ℝ} (hc0 : 0 < c)
    (hg : 2 * (H : ℝ) * c = 2 ^ ((F : ℤ) - 1074)) (hF : F ≤ 2045) (hK : K < 2 ^ 53)
    (hFK : F = 0 ∨ 2 ^ 52 - 1 ≤ K) (hN0 : F ≠ 0 → 2 ^ 53 * H + 64 ≤ N + H)
    (hlo : 2 * K * H + 64 ≤ N) (hhi : N + 64 < (2 * K + 2) * H)
    (hs1 : (N : ℝ) * c - 64 * c < s) (hs2 : s < N * c + 64 * c) :
    InN64 (K + F * 2 ^ 52) s := by
  have hlo' : (2 * K * H + 64 : ℝ) ≤ N := by exact_mod_cast hlo
  have hhi' : (N + 64 : ℝ) < (2 * K + 2) * H := by exact_mod_cast hhi
  have hsl : (2 * K * H : ℝ) * c < s := by nlinarith only [hlo', hs1, hc0]
  have hsu : s < (2 * K + 2) * H * c := by nlinarith only [hhi', hs2, hc0]
  refine inN_step (by omega) ?_ ?_
  · by_cases hKF : F = 0 ∨ 2 ^ 52 ≤ K
    · rw [(paW_val hF hK.le hKF (by omega)).2, ← hg]
      linarith only [hsl]
    · push Not at hKF
      have hK1 : K = 2 ^ 52 - 1 := by omega
      subst hK1
      rw [(paW_below (by omega) hF).2, ← hg]
      have h0 : (2 ^ 53 * H + 64 : ℝ) ≤ N + H := by exact_mod_cast hN0 hKF.1
      nlinarith only [h0, hs1, hc0]
  · by_cases htop : K + F * 2 ^ 52 + 1 = 0x7ff0000000000000
    · exact .inl htop
    · right
      rw [show K + F * 2 ^ 52 + 1 = (K + 1) + F * 2 ^ 52 by ring,
        (paW_val hF (by omega) (by omega) (by omega)).2, ← hg]
      push_cast
      linarith only [hsu]

/-- **A grid point near `N`**: the word `K + F·2^52` within `128·c` of `s`, or `+∞` past the
largest finite. -/
private theorem paIn_und {N H K F : ℕ} {c s : ℝ} (hc0 : 0 < c)
    (hg : 2 * (H : ℝ) * c = 2 ^ ((F : ℤ) - 1074)) (hF : F ≤ 2045) (hK : K ≤ 2 ^ 53)
    (hFK : F = 0 ∨ 2 ^ 52 ≤ K) (hH : 128 < H) (h1 : 2 * K * H ≤ N + 64) (h2 : N < 2 * K * H + 64)
    (hs1 : (N : ℝ) * c - 64 * c < s) (hs2 : s < N * c + 64 * c) :
    (K + F * 2 ^ 52 < 0x7ff0000000000000 →
      |s - val (ExecFloat.Binary.ofNatBits (K + F * 2 ^ 52) : Binary64)| < 128 * c) ∧
      (¬ K + F * 2 ^ 52 < 0x7ff0000000000000 → 2 ^ 1024 - 2 ^ 971 < s) := by
  have h1' : (2 * K * H : ℝ) ≤ N + 64 := by exact_mod_cast h1
  have h2' : (N : ℝ) < 2 * K * H + 64 := by exact_mod_cast h2
  have hsK1 : (2 * K * H : ℝ) * c - 128 * c < s := by nlinarith only [h1', hs1, hc0]
  have hsK2 : s < (2 * K * H : ℝ) * c + 128 * c := by nlinarith only [h2', hs2, hc0]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [(paW_val hF hK hFK hw).2, ← hg, abs_lt]
    constructor <;> nlinarith only [hsK1, hsK2]
  · have hF5 : F = 2045 := by omega
    have hK5 : K = 2 ^ 53 := by omega
    subst hF5 hK5
    have hH' : (128 : ℝ) < H := by exact_mod_cast hH
    have hHc : (2 * 2 ^ 53 * H : ℝ) * c = 2 ^ 1024 := by
      rw [show (2 * 2 ^ 53 * H : ℝ) * c = 2 ^ 53 * (2 * H * c) by ring, hg]; norm_num
    have h971 : 128 * c < 2 ^ 971 := by
      have : (2 : ℝ) * H * c = 2 ^ 971 := by rw [hg]; norm_num
      nlinarith only [this, hH', hc0]
    push_cast at hsK1
    linarith only [hsK1, hHc, h971]

/-! ## The output -/

/-- The half-step counts `⌊(N ± 64)/H⌋` bound the grid point. -/
private theorem paJ_bounds' {R sh : ℕ} (hR : R < 2 ^ 256) :
    2 ^ 53 / 2 ^ sh ≤ (2 ^ 256 + R + 64) / 2 ^ (203 + sh) ∧
      (2 ^ 256 + R + 64) / 2 ^ (203 + sh) ≤ 2 ^ 54 / 2 ^ sh := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  constructor
  · apply Nat.div_le_div_right
    rw [Nat.le_div_iff_mul_le (by positivity)]; norm_num; omega
  · apply Nat.div_le_div_right
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; norm_num; omega

/-- The floor of a quotient, from both sides. -/
private theorem div_bounds (a H : ℕ) (hH : 0 < H) : a / H * H ≤ a ∧ a < (a / H + 1) * H :=
  ⟨Nat.div_mul_le_self _ _, by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hH⟩

/-- **The output**: for `s` within `64·c` of `(2^256 + R)·c`, `c = 2^(ie' - 2304)`, the word
`paOutIn R ie'` encloses `s`, or with its top bit set is a binary64 within `128·c` of `s`. -/
theorem paOutIn_spec {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^ ((ie' : ℤ) - 2304)) :
    (paOutIn R ie' < 2 ^ 63 → InN64 (paOutIn R ie') s) ∧
      (2 ^ 63 ≤ paOutIn R ie' → paOutIn R ie' - 2 ^ 63 < 0x7ff0000000000000 ∧
        |s - val (ExecFloat.Binary.ofNatBits (paOutIn R ie' - 2 ^ 63) : Binary64)| <
          128 * (2 : ℝ) ^ ((ie' : ℤ) - 2304)) := by
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  set N := 2 ^ 256 + R with hN
  have hNr : (N : ℝ) = 2 ^ 256 + R := by rw [hN]; push_cast; ring
  have hR' : (R : ℝ) < 2 ^ 256 := by exact_mod_cast hR
  have hR0 : (0 : ℝ) ≤ R := by positivity
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have hs1' : (N : ℝ) * c - 64 * c < s := by linarith only [hs1]
  have hs2' : s < (N : ℝ) * c + 64 * c := by linarith only [hs2]
  have hsl : (2 ^ 256 - 64) * c < s := by
    have : 2 ^ 256 * c ≤ N * c := mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hR0]) hc0.le
    linarith only [this, hs1]
  have hsu : s < (2 ^ 257 + 64) * c := by
    have : (N : ℝ) * c ≤ 2 ^ 257 * c := mul_le_mul_of_nonneg_right (by rw [hNr]; linarith only [hR']) hc0.le
    linarith only [this, hs2]
  have hs0 : 0 < s := lt_trans (by positivity) hsl
  unfold paOutIn
  by_cases hov : 3072 ≤ ie'
  · rw [ite_eq_left hov]
    refine ⟨fun _ => inN_top ?_, fun h => absurd h (by norm_num)⟩
    have hc1 : (2 : ℝ) ^ (768 : ℤ) ≤ c := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 1024 - 2 ^ 971 < (2 ^ 256 - 64) * 2 ^ (768 : ℤ) := by norm_num
    nlinarith only [this, hc1, hsl]
  rw [ite_eq_right hov]
  by_cases hun : ie' < 972
  · rw [ite_eq_left hun]
    refine ⟨fun _ => inN_zero hs0 ?_, fun h => absurd h (by norm_num)⟩
    have hc1 : c ≤ (2 : ℝ) ^ (-1333 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : (2 ^ 257 + 64) * (2 : ℝ) ^ (-1333 : ℤ) < 2 ^ (-1074 : ℤ) := by norm_num
    have := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ 2 ^ 257 + 64 by norm_num)
    exact (hsu.trans_le this).trans h1
  rw [ite_eq_right hun]
  simp only
  -- the half-step counts
  set sh := paSh ie' with hshd
  set H := 2 ^ (203 + sh) with hHd
  have hJdiv : ∀ M, M / 2 ^ 203 / 2 ^ sh = M / H := fun M => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hEu : (paEU : ℕ) = 64 := rfl
  rw [hJdiv, hJdiv, hEu]
  have hsh54 : sh ≤ 54 := by rw [hshd, paSh]; split_ifs <;> omega
  have hH203 : 2 ^ 203 ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH0 : 0 < H := by omega
  set F := if 1026 ≤ ie' then ie' - 1026 else 0 with hFd
  have hF : F ≤ 2045 := by rw [hFd]; split_ifs <;> omega
  have hF0 : F ≠ 0 → sh = 0 ∧ H = 2 ^ 203 := fun h => by
    have : 1026 ≤ ie' := by by_contra h'; rw [hFd, ite_eq_right h'] at h; exact h rfl
    have : sh = 0 := by rw [hshd, paSh, ite_eq_left this]
    exact ⟨this, by rw [hHd, this]⟩
  have hg : 2 * (H : ℝ) * c = 2 ^ ((F : ℤ) - 1074) := by
    rw [hc, hHd]; push_cast
    rw [← pow_succ', ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    rw [hFd, hshd, paSh]
    split_ifs with h <;> push_cast [h, show ie' ≤ 1026 ∨ 1026 ≤ ie' from le_total _ _] <;> omega
  set Jp := (N + 64) / H with hJp
  set Jm := (N - 64) / H with hJm
  obtain ⟨hp1, hp2⟩ := div_bounds (N + 64) H hH0
  obtain ⟨hm1, hm2⟩ := div_bounds (N - 64) H hH0
  rw [← hJp] at hp1 hp2
  rw [← hJm] at hm1 hm2
  obtain ⟨hJ1, hJ2⟩ := paJ_bounds' (sh := sh) hR
  rw [← hN, ← hHd, ← hJp] at hJ1 hJ2
  have hJmp : Jm ≤ Jp := Nat.div_le_div_right (by omega)
  have hJpm : Jp ≤ Jm + 1 := by
    have : Jp * H < (Jm + 2) * H := by
      rw [show (Jm + 2) * H = (Jm + 1) * H + H by ring]; omega
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  by_cases hund : Jp ≠ Jm ∧ Jp % 2 = 0
  · rw [ite_eq_left hund]
    have hJe : Jp = 2 * (Jp / 2) := by omega
    have hK : Jp / 2 ≤ 2 ^ 53 := by
      have : 2 ^ 54 / 2 ^ sh ≤ 2 ^ 54 := Nat.div_le_self _ _
      omega
    have hFK : F = 0 ∨ 2 ^ 52 ≤ Jp / 2 := by
      by_cases h : F = 0
      · exact .inl h
      · right; rw [(hF0 h).1, pow_zero, Nat.div_one] at hJ1; omega
    have h1 : 2 * (Jp / 2) * H ≤ N + 64 := by rw [← hJe]; exact hp1
    have h2 : N < 2 * (Jp / 2) * H + 64 := by
      rw [← hJe, show Jp = Jm + 1 by omega]; omega
    obtain ⟨u1, u2⟩ := paIn_und hc0 hg hF hK hFK (by omega) h1 h2 hs1' hs2'
    by_cases hw : Jp / 2 + F * 2 ^ 52 < 0x7ff0000000000000
    · rw [ite_eq_left hw]
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel]
      exact u1 hw
    · rw [ite_eq_right hw]
      exact ⟨fun _ => inN_top (u2 hw), fun h => absurd h (by norm_num)⟩
  · rw [ite_eq_right hund]
    have hJeq : Jp / 2 = Jm / 2 := by omega
    have hlo : 2 * (Jm / 2) * H + 64 ≤ N := by
      have : 2 * (Jm / 2) * H ≤ Jm * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have hhi : N + 64 < (2 * (Jm / 2) + 2) * H := by
      have : (Jp + 1) * H ≤ (2 * (Jm / 2) + 2) * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have hK : Jm / 2 < 2 ^ 53 := by
      have : 2 * (Jm / 2) * 2 ^ 203 ≤ 2 * (Jm / 2) * H := Nat.mul_le_mul_left _ hH203
      omega
    have hFK : F = 0 ∨ 2 ^ 52 - 1 ≤ Jm / 2 := by
      by_cases h : F = 0
      · exact .inl h
      · right
        rw [(hF0 h).2] at hm2
        have : (2 ^ 53 - 1) * 2 ^ 203 < (Jm + 1) * 2 ^ 203 := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
    have hN0 : F ≠ 0 → 2 ^ 53 * H + 64 ≤ N + H := fun h => by rw [(hF0 h).2]; omega
    have hres := paIn_step hc0 hg hF hK hFK hN0 hlo hhi hs1' hs2'
    exact ⟨fun _ => hres, fun h => absurd h (by omega)⟩

/-- **The output names a binary64 near `s`**: where its top bit is set, the rest of the word is a
finite binary64 within `2^-248·s` of `s` (as `paOutIn_spec`, for `s` within `64·c` of `R`'s
value). -/
theorem paOutIn_near {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hw : 2 ^ 63 ≤ paOutIn R ie') :
    paOutIn R ie' - 2 ^ 63 < 0x7ff0000000000000 ∧
      |s - val (ExecFloat.Binary.ofNatBits (paOutIn R ie' - 2 ^ 63) : Binary64)| < s / 2 ^ 248 := by
  obtain ⟨hl, hd⟩ := (paOutIn_spec hR hs).2 hw
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  have hsl : (2 ^ 256 - 64) * c < s := by
    obtain ⟨hs1, -⟩ := abs_lt.1 hs
    have hN : (2 ^ 256 : ℝ) ≤ ((2 ^ 256 + R : ℕ) : ℝ) := by
      push_cast; linarith only [show (0:ℝ) ≤ R by positivity]
    nlinarith only [hs1, hN, hc0]
  refine ⟨hl, hd.trans_le ?_⟩
  rw [le_div_iff₀ (by norm_num)]
  nlinarith only [hsl, hc0]

/-- **The output under an axiom**: where every binary64 within `s/2^248` of `s` is `s`, the word
`paOutIn R ie'` encloses `s` (for `atan2pi_in`, whose output needs no exact check). -/
theorem paOutIn_in {R ie' : ℕ} {s : ℝ} (hR : R < 2 ^ 256)
    (hs : |s - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| < 64 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hax : ∀ z : Binary64, Fin64 z → |s - val z| < s / 2 ^ 248 → s = val z) :
    InN64 (paOutIn R ie') s := by
  by_cases hw : paOutIn R ie' < 2 ^ 63
  · exact (paOutIn_spec hR hs).1 hw
  obtain ⟨hl, hd⟩ := paOutIn_near hR hs (by omega)
  have := inN_exact hl (hax _ (fin_of_word hl) hd).symm
  rwa [Nat.sub_add_cancel (by omega)] at this

end Mathri.Pow
