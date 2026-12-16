/-
Lemmas of the tiny branch of the binary64 `atan2_in` (`Mathri.Atan2.F64.IN.Tiny`): the words just
below `+∞` and their successors (`encl_adj`), no binary64 in `[Q - Q/2^109, Q)` for `Q = a/b`
(`tinyIn_grid_gap`), and the exact word test of `a > q·b` (`tinyIn_test_iff`).
-/
module

public import Mathri.F64.Directed
public import Mathri.Atan2.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Sign
public import Mathri.Atan2.F64.CR.Tiny

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## Words and values -/

/-- A word with a clear sign below `+∞`: finite, nonnegative, `wM w·2^(wE w - 1075)`. -/
theorem tinyIn_dec_val {w : ℕ} (h : w < 0x7ff0000000000000) :
    Fin64 (d64 w) ∧ val (d64 w) = (wM w : ℝ) * 2 ^ ((wE w : ℤ) - 1075) := by
  have ht : ExecFloat.Binary.toNatBits (d64 w) = w := toNatBits_ofNatBits_lt _ (by omega)
  have hf : Fin64 (d64 w) := by
    show ExecFloat.Binary.isFinite _ = true
    rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ?_⟩
  have hd := abs_val_dec hf
  rw [ht, Nat.mod_eq_of_lt (by omega)] at hd
  rw [← hd, abs_of_nonneg ((val_word_sign _ hf).1 (by rw [ht]; omega))]

/-- **Adjacent words enclose strictly** what lies strictly between their values. -/
theorem encl_adj {w : ℕ} (hw : w + 1 < 0x7ff0000000000000) {v : ℝ}
    (h1 : val (d64 w) < v) (h2 : v < val (d64 (w + 1))) :
    EnclX (d64 w) (d64 (w + 1)) v := by
  obtain ⟨f1, -⟩ := tinyIn_dec_val (w := w) (by omega)
  obtain ⟨f2, -⟩ := tinyIn_dec_val hw
  have h0 : 0 ≤ val (d64 w) := by
    have := (tinyIn_dec_val (w := w) (by omega)).2
    rw [this]; positivity
  -- no finite binary64 strictly between
  have gap : ∀ z : Binary64, Fin64 z → val (d64 w) < val z → val z < val (d64 (w + 1)) → False := by
    intro z fz hz1 hz2
    obtain ⟨-, -, vz⟩ := w64_abs fz
    have hz0 : 0 < val z := lt_of_le_of_lt h0 hz1
    rw [abs_of_pos hz0] at vz
    have wz := w64_fin fz
    set u := ExecFloat.Binary.toNatBits z % 2 ^ 63
    rcases lt_or_ge w u with hu | hu
    · rcases Nat.lt_or_ge u (w + 1) with hu' | hu'
      · omega
      · rcases Nat.lt_or_eq_of_le hu' with hu' | hu'
        · have := w64_lt hu' wz; rw [vz] at this; linarith only [this, hz2]
        · rw [hu', vz] at hz2; exact lt_irrefl _ hz2
    · rcases Nat.lt_or_eq_of_le hu with hu | hu
      · have := w64_lt hu (by omega); rw [vz] at this; linarith only [this, hz1]
      · rw [← hu, vz] at hz1; exact lt_irrefl _ hz1
  have hne : d64 w ≠ d64 (w + 1) := by
    intro h; have := congrArg val h; linarith only [this, h1, h2]
  refine ⟨⟨.inr ⟨f1, h1.le⟩, .inr ⟨f2, h2.le⟩, fun z fz hl hg => ?_⟩, fun _ z fz hz => ?_,
    fun _ _ hz => ?_, fun hv => ?_⟩
  · rcases hl with hl | ⟨-, hl⟩
    · exact ninf_not_fin (hl ▸ f1)
    rcases hg with hg | ⟨-, hg⟩
    · exact pinf_not_fin (hg ▸ f2)
    exact gap z fz hl hg
  · exact gap z fz (hz ▸ h1) (hz ▸ h2)
  · unfold signBit
    rw [decide_eq_false_iff_not, not_le, toNatBits_ofNatBits_lt _ (by omega)]; omega
  · exact absurd (lt_of_le_of_lt h0 h1) (not_lt.2 hv.le)

/-- The successor's value: one step `2^(wE w - 1075)` up. -/
theorem tinyIn_succ_val {w : ℕ} (h : w + 1 < 0x7ff0000000000000) :
    val (d64 (w + 1)) = val (d64 w) + 2 ^ ((wE w : ℤ) - 1075) := by
  rw [(tinyIn_dec_val h).2, (tinyIn_dec_val (w := w) (by omega)).2]
  by_cases hB : 2 ^ 52 ≤ w ∧ w % 2 ^ 52 = 2 ^ 52 - 1
  · have e1 : wE (w + 1) = wE w + 1 := by unfold wE; omega
    have e2 : wM (w + 1) = 2 ^ 52 := by unfold wM wE; omega
    have e3 : wM w = 2 ^ 53 - 1 := by unfold wM wE; omega
    rw [e1, e2, e3]
    push_cast
    rw [show ((wE w : ℤ) + 1 - 1075) = ((wE w : ℤ) - 1075) + 1 by ring, zpow_add₀ two_ne_zero]
    ring
  · have e1 : wE (w + 1) = wE w := by unfold wE; omega
    have e2 : wM (w + 1) = wM w + 1 := by unfold wM wE; omega
    rw [e1, e2]; push_cast; ring

/-! ## No binary64 just below `Q` -/

/-- A positive real lies in a binade. -/
private theorem binade' {x : ℝ} (hx : 0 < x) : ∃ E : ℤ, (2 : ℝ) ^ E ≤ x ∧ x < 2 ^ (E + 1) := by
  refine ⟨Int.log 2 x, ?_, ?_⟩
  · have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hx; exact_mod_cast this
  · have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) x; exact_mod_cast this

/-- `n·2^e - m·2^f` is an integer multiple of `2^c`, `c` below both exponents. -/
private theorem lat_sub' (n m : ℤ) {e f c : ℤ} (h1 : c ≤ e) (h2 : c ≤ f) :
    ∃ K : ℤ, (n : ℝ) * 2 ^ e - m * 2 ^ f = K * 2 ^ c := by
  refine ⟨n * 2 ^ (e - c).toNat - m * 2 ^ (f - c).toNat, ?_⟩
  have he : (2 : ℝ) ^ e = 2 ^ (e - c).toNat * 2 ^ c := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  have hf : (2 : ℝ) ^ f = 2 ^ (f - c).toNat * 2 ^ c := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
  rw [he, hf]; push_cast; ring

/-- A nonzero integer multiple of `2^c` is at least `2^c` in absolute value. -/
private theorem int_gap' {x : ℝ} {c : ℤ} (K : ℤ) (hx : x = K * 2 ^ c) (hne : x ≠ 0) :
    2 ^ c ≤ |x| := by
  have hK : K ≠ 0 := by rintro rfl; simp at hx; exact hne hx
  have : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK
  rw [hx, abs_mul, abs_of_pos (two_zpow_pos c)]
  exact le_mul_of_one_le_left (two_zpow_pos c).le this

/-- **No grid point in `[Q - Q/2^109, Q)`** for `Q = a/b`. -/
theorem tinyIn_grid_gap {a b Q g : ℝ} (ga : OnGrid a) (gb : OnGrid b) (hb : 0 < b)
    (hQ : Q = a / b) (hQ0 : 0 < Q) (gg : OnGrid g) (h1 : Q - Q / 2 ^ 109 ≤ g) (h2 : g < Q) :
    False := by
  have hq2 : Q / 2 ^ 109 < Q / 2 := div_lt_div_of_pos_left hQ0 (by norm_num) (by norm_num)
  have hg0 : 0 < g := by linarith only [h1, hq2, hQ0]
  obtain ⟨E, hE1, hE2⟩ := binade' hg0
  -- `g` on a lattice `2^F` with `Q/2^109 < 2^(F-54)`
  obtain ⟨F, n, hn, hF⟩ : ∃ (F n : ℤ), g = n * 2 ^ F ∧ Q / 2 ^ 109 < 2 ^ (F - 54) := by
    have hQg : Q < 2 * g := by linarith only [h1, hq2]
    by_cases hE : -1022 ≤ E
    · obtain ⟨n, h⟩ := exists_int_of_le gg E (by rw [abs_of_pos hg0]; exact hE1)
      refine ⟨E - 52, n, h, ?_⟩
      have e : (2 : ℝ) ^ (E - 52 - 54) = 2 ^ (E + 1) * 2 ^ (-107 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; congr 1; ring
      rw [e, show (2 : ℝ) ^ (-107 : ℤ) = 1 / 2 ^ 107 by norm_num]
      have hp := two_zpow_pos (E + 1)
      have : Q / 2 ^ 109 < 2 * 2 ^ (E + 1) / 2 ^ 109 :=
        div_lt_div_of_pos_right (by linarith only [hQg, hE2]) (by norm_num)
      linarith only [this, hp]
    · obtain ⟨m, e, hm, -, he⟩ := gg
      refine ⟨-1074, m * 2 ^ (e + 1074).toNat, ?_, ?_⟩
      · rw [hm]; push_cast
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 2; omega
      · have h3 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have e : (2 : ℝ) ^ (-1074 - 54 : ℤ) = 2 ^ (-1022 : ℤ) * (1 / 2 ^ 106) := by
          rw [show (-1074 - 54 : ℤ) = -1022 + -106 by norm_num, zpow_add₀ two_ne_zero]; norm_num
        rw [e]
        have hX := two_zpow_pos (-1022)
        have : Q / 2 ^ 109 < 2 * 2 ^ (E + 1) / 2 ^ 109 :=
          div_lt_div_of_pos_right (by linarith only [hQg, hE2]) (by norm_num)
        generalize (2 : ℝ) ^ (-1022 : ℤ) = X at hX h3 ⊢
        generalize (2 : ℝ) ^ (E + 1) = Y at h3 this
        linarith only [this, h3, hX]
  obtain ⟨na, ea, ha, hna, -⟩ := ga
  obtain ⟨Eb, hEb1, hEb2⟩ := binade' hb
  obtain ⟨nb, hnb⟩ := exists_int_of_le gb Eb (by rw [abs_of_pos hb]; exact hEb1)
  have hMb : a - g * b = (na : ℝ) * 2 ^ ea - (n * nb : ℤ) * 2 ^ (F + (Eb - 52)) := by
    rw [ha, hn, hnb]; push_cast
    rw [zpow_add₀ two_ne_zero]; ring
  have hne' : a - g * b ≠ 0 := by
    intro h0
    have : g = a / b := by rw [eq_div_iff hb.ne']; linarith only [h0]
    rw [← hQ] at this; linarith only [this, h2]
  have hup : |a - g * b| ≤ a / 2 ^ 109 := by
    have e : b * (a / b) = a := by field_simp
    have : a - g * b = b * (Q - g) := by rw [hQ]; linear_combination -e
    rw [this, abs_mul, abs_of_pos hb, abs_of_nonneg (by linarith only [h2])]
    have hbQ : b * (Q / 2 ^ 109) = a / 2 ^ 109 := by rw [hQ]; field_simp
    rw [← hbQ]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1]) hb.le
  rcases le_total ea (F + (Eb - 52)) with hc | hc
  · obtain ⟨K, hK⟩ := lat_sub' na (n * nb) le_rfl hc
    have h1' := int_gap' K (hMb.trans hK) hne'
    have hna' : (na : ℝ) < 2 ^ 53 := by
      have : |(na : ℝ)| < 2 ^ 53 := by exact_mod_cast hna
      exact (le_abs_self _).trans_lt this
    have hpa := two_zpow_pos ea
    have h2' : a < 2 ^ 53 * 2 ^ ea := by rw [ha]; exact mul_lt_mul_of_pos_right hna' hpa
    have : a / 2 ^ 109 < 2 ^ ea := by
      rw [div_lt_iff₀ (by norm_num)]; nlinarith only [h2', hpa]
    linarith only [h1', hup, this]
  · obtain ⟨K, hK⟩ := lat_sub' na (n * nb) hc le_rfl
    have h1' := int_gap' K (hMb.trans hK) hne'
    have hq0 : 0 < Q / 2 ^ 109 := by positivity
    have hbQ : a / 2 ^ 109 = b * (Q / 2 ^ 109) := by rw [hQ]; field_simp
    have h2' : b * (Q / 2 ^ 109) < 2 ^ (Eb + 1) * (Q / 2 ^ 109) :=
      mul_lt_mul_of_pos_right hEb2 hq0
    have h3 : 2 ^ (Eb + 1) * (Q / 2 ^ 109) < 2 ^ (Eb + 1) * 2 ^ (F - 54) :=
      mul_lt_mul_of_pos_left hF (two_zpow_pos _)
    have e : (2 : ℝ) ^ (Eb + 1) * 2 ^ (F - 54) ≤ 2 ^ (F + (Eb - 52)) := by
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h1', hup, h2', h3, e, hbQ]

/-! ## The exact test -/

/-- **The word test is `a > q·b`**: with `A`, `B`, `K` the significands and `ea`, `eb`, `ek` the
exponents of `a`, `b`, `q`, `q` within half an ulp of `a/b` and `K ≥ 1`. -/
theorem tinyIn_test_iff {A B K ea eb ek : ℕ} (hA : A < 2 ^ 53) (hB1 : 2 ^ 52 ≤ B) (hB2 : B < 2 ^ 53)
    (hK1 : 1 ≤ K) (hK2 : K < 2 ^ 53) (hea : ea < 2 ^ 11) (heb : 1 ≤ eb) (heb2 : eb < 2 ^ 11) (hek : 1 ≤ ek)
    (hek2 : ek < 2 ^ 11)
    (hr : |(A : ℝ) * 2 ^ ((ea : ℤ) - 1075) / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) -
      (K : ℝ) * 2 ^ ((ek : ℤ) - 1075)| ≤ 2 ^ ((ek : ℤ) - 1075) / 2) :
    let s : BitVec 64 := BitVec.ofNat 64 ea + 1077#64 - BitVec.ofNat 64 ek - BitVec.ofNat 64 eb
    let t : BitVec 64 :=
      if s.toNat < (64#64).toNat then BitVec.ofNat 64 A <<< (s.toNat % 64) else 0#64
    let D := t - ((BitVec.ofNat 64 K * BitVec.ofNat 64 B) <<< 2)
    ((D - 1#64).toNat < (0x7fffffffffffffff#64).toNat ↔
      (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) <
        (A : ℝ) * 2 ^ ((ea : ℤ) - 1075)) := by
  intro s t D
  -- the integer `X = A·2^σ - 4KB`, `σ = ea + 1077 - ek - eb`, times `2^(ek+eb-2152)`
  set σ : ℤ := (ea : ℤ) + 1077 - ek - eb with hσ
  have pB : (0 : ℝ) < B := by have : (2 : ℝ) ^ 52 ≤ B := by exact_mod_cast hB1
                              linarith only [this]
  set u : ℝ := 2 ^ ((ek : ℤ) + eb - 2152) with hu
  have hu0 : 0 < u := two_zpow_pos _
  have hka : (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) = A * 2 ^ σ * u := by
    rw [hu, mul_assoc, ← zpow_add₀ two_ne_zero]; congr 2; rw [hσ]; ring
  have hkb : (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
      4 * K * B * u := by
    rw [hu, show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
    rw [show (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
      K * B * (2 ^ ((ek : ℤ) - 1075) * 2 ^ ((eb : ℤ) - 1075)) by ring, ← zpow_add₀ two_ne_zero]
    rw [show (2 : ℝ) ^ (2 : ℤ) * K * B * 2 ^ ((ek : ℤ) + eb - 2152) =
      K * B * (2 ^ (2 : ℤ) * 2 ^ ((ek : ℤ) + eb - 2152)) by ring, ← zpow_add₀ two_ne_zero]
    congr 2; ring
  -- `|A·2^σ - 4KB| ≤ 2B`
  have hX : |(A : ℝ) * 2 ^ σ - 4 * K * B| ≤ 2 * B := by
    have hbv : (0 : ℝ) < (B : ℝ) * 2 ^ ((eb : ℤ) - 1075) := mul_pos pB (two_zpow_pos _)
    have e1 : (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) -
        (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) =
        ((A : ℝ) * 2 ^ σ - 4 * K * B) * u / ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) := by
      rw [sub_mul, ← hka, ← hkb]; field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hbv,
      div_le_iff₀ hbv] at hr
    have e2 : 2 ^ ((ek : ℤ) - 1075) / 2 * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) = 2 * B * u := by
      rw [hu]
      rw [show 2 ^ ((ek : ℤ) - 1075) / 2 * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) =
        B * (2 ^ ((ek : ℤ) - 1075) * 2 ^ ((eb : ℤ) - 1075)) / 2 by ring, ← zpow_add₀ two_ne_zero]
      rw [show (2 : ℝ) * B * 2 ^ ((ek : ℤ) + eb - 2152) =
        B * (2 ^ (2 : ℤ) * 2 ^ ((ek : ℤ) + eb - 2152)) / 2 by
          rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; ring, ← zpow_add₀ two_ne_zero]
      congr 3; ring
    rw [e2] at hr
    exact le_of_mul_le_mul_right hr hu0
  have hB' : (B : ℝ) < 2 ^ 53 := by exact_mod_cast hB2
  have hA' : (A : ℝ) < 2 ^ 53 := by exact_mod_cast hA
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  -- `σ ≥ 0`: `A·2^σ ≥ 4KB - 2B ≥ 2B ≥ 2^53 > A·2^-1`
  have hσ0 : 0 ≤ σ := by
    by_contra hneg
    push Not at hneg
    have hp : (2 : ℝ) ^ σ ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hl := (abs_le.1 hX).1
    have hA2 : (A : ℝ) * 2 ^ σ ≤ A * 2 ^ (-1 : ℤ) :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    have : (4 : ℝ) * K * B ≥ 4 * B := by nlinarith only [hK', pB]
    have hB52 : (2 : ℝ) ^ 52 ≤ B := by exact_mod_cast hB1
    norm_num at hA2
    linarith only [hl, hA2, this, hA', hB52]
  obtain ⟨σn, hσn⟩ : ∃ σn : ℕ, σ = σn := ⟨σ.toNat, by omega⟩
  have hsv : s.toNat = σn := by
    have : (ea + 1077 : ℕ) = σn + ek + eb := by omega
    simp only [s, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- the integer `X = T0 - P0` and its word
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, T0 = A * 2 ^ σn := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, P0 = 4 * K * B := ⟨_, rfl⟩
  have hXr : ((T0 : ℝ) - P0) = (A : ℝ) * 2 ^ σ - 4 * K * B := by
    rw [hT0, hP0, hσn, zpow_natCast]; push_cast; ring
  have hXb : (T0 : ℤ) - P0 ≤ 2 * B ∧ -(2 * (B : ℤ)) ≤ (T0 : ℤ) - P0 := by
    have h := abs_le.1 hX
    rw [← hXr] at h
    constructor
    · have : ((T0 : ℝ) - P0) ≤ 2 * B := h.2
      exact_mod_cast this
    · have : -(2 * (B : ℝ)) ≤ (T0 : ℝ) - P0 := h.1
      exact_mod_cast this
  have ht : t.toNat = T0 % 2 ^ 64 := by
    simp only [t, hsv, BitVec.toNat_ofNat, hT0]
    split_ifs with h
    · rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show A < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show σn < 64 by omega), Nat.shiftLeft_eq]
    · rw [show σn = 64 + (σn - 64) by omega, pow_add, ← mul_assoc, Nat.mul_comm A, mul_assoc,
        Nat.mul_mod_right]
      rfl
  have hP : ((BitVec.ofNat 64 K * BitVec.ofNat 64 B) <<< 2).toNat = P0 % 2 ^ 64 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B < 2 ^ 64 by omega),
      Nat.mod_mul_mod, hP0, show K * B * 2 ^ 2 = 4 * K * B by ring]
  have hDt : D.toNat = (2 ^ 64 - P0 % 2 ^ 64 + T0 % 2 ^ 64) % 2 ^ 64 := by
    simp only [D, BitVec.toNat_sub, ht, hP]
  have hXr2 : (K : ℝ) * 2 ^ ((ek : ℤ) - 1075) * ((B : ℝ) * 2 ^ ((eb : ℤ) - 1075)) <
      (A : ℝ) * 2 ^ ((ea : ℤ) - 1075) ↔ P0 < T0 := by
    rw [hka, hkb]
    constructor
    · intro h
      have h' : (4 : ℝ) * K * B < A * 2 ^ σ := lt_of_mul_lt_mul_right h hu0.le
      have : (P0 : ℝ) < T0 := by linarith only [h', hXr]
      exact_mod_cast this
    · intro h
      have h' : (P0 : ℝ) < T0 := by exact_mod_cast h
      exact mul_lt_mul_of_pos_right (by linarith only [h', hXr]) hu0
  rw [hXr2, BitVec.toNat_sub, hDt, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
  omega

end Mathri.Atan2
