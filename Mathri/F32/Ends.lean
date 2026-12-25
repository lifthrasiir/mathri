/-
The ends of a binary32 interval version from a binary64 kernel value `v` (`tailF`):

    c = RN32(v), wc = bits(c)
    e = v - c                       exact (Sterbenz's lemma, `sub_rn_exact`)
    [c, c]                          e = ±0
    [c, c⁺]                         e > 0, c⁺ the next binary32 above c (word wc + 1, or wc - 1 for c < 0)
    [c⁻, c]                         e < 0, c⁻ the next binary32 below c (word wc - 1, or wc + 1 for c < 0)

computed without a branch: the steps come from the sign word of `e`, as in `mathri_hypotf_in`,
negated for a negative `c`.

`tailIR` is the program (`tailIR_eval`). `tail_encl`: when `v` is within `b` of the exact result `f`, and no binary32 other than `f` itself
lies within `b` of `f`, the ends enclose `f`; with no binary32 at all within `b` of `f` (the strict
form of a table-maker's-dilemma axiom), they enclose it strictly (`Mathri.F32.tail_enclX`).
-/
module

public import Mathri.F32.Interval
public import Mathri.F64.Cvt
import Mathri.F64.FastSum
public import Mathri.F64.Interval
public import Mathri.IR
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The exact difference `v - RN32(v)` -/

private theorem onGrid_two_mul {g : ℝ} (h : OnGrid g) : OnGrid (2 * g) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

/-- `c = RN(a)` and `a` lie within a factor 2 of each other, with the same sign. -/
private theorem rn_factor2 {a g : ℝ} (hg : g = Model.roundAt fmt a) (g0 : 0 < g) :
    0 < a ∧ g ≤ 2 * a ∧ a ≤ 2 * g := by
  have n0 := round_nearest onGrid_zero a
  rw [← hg] at n0
  have ha : 0 < a := by
    by_contra h
    rw [not_lt] at h
    rw [abs_of_nonneg (by linarith only [g0, h]), zero_sub, abs_neg, abs_of_nonpos h] at n0
    linarith only [n0, g0]
  have gg : OnGrid g := hg ▸ onGrid_roundAt a
  have n2 := round_nearest (onGrid_two_mul gg) a
  rw [← hg] at n2
  refine ⟨ha, ?_, ?_⟩
  · rw [zero_sub, abs_neg, abs_of_pos ha] at n0
    linarith only [(abs_le.1 n0).2]
  · by_contra h
    rw [not_le] at h
    rw [abs_of_neg (by linarith only [h, g0]), abs_of_neg (by linarith only [h])] at n2
    linarith only [n2, g0]

set_option maxRecDepth 8000 in
/-- **`v - RN32(v)` is exact** in binary64. -/
theorem sub_rn_exact {v : Binary64} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndF v))
    (hcv : val (F64.rndF v) = Model.roundAt fmt (F64.val v)) :
    F64.Fin64 (v - F64.extF (F64.rndF v)) ∧
      F64.val (v - F64.extF (F64.rndF v)) = F64.val v - val (F64.rndF v) := by
  obtain ⟨fd, vd⟩ := F64.ext_spec hc
  set g := val (F64.rndF v) with hgd
  set a := F64.val v with had
  have hgb := abs_val_lt _ hc
  rw [← hgd] at hgb
  -- `|a| < 2^129`
  have hab : |a| ≤ 2 ^ (129 : ℤ) := by
    have h := round_err a
    rw [← hcv] at h
    have t := abs_sub_abs_le_abs_sub a g
    rw [abs_sub_comm] at t
    have u0 : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
    have η0 : (η : ℝ) ≤ 1 := by norm_num [η]
    rw [u0] at h
    have e : (2 : ℝ) ^ (129 : ℤ) = 2 * 2 ^ (128 : ℤ) := by
      rw [show (129 : ℤ) = 128 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have p := two_zpow_pos (128 : ℤ)
    rw [e]
    have : (1 : ℝ) ≤ 2 ^ (128 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    nlinarith [abs_nonneg a]
  have fs : F64.Fin64 (v - F64.extF (F64.rndF v)) := by
    refine F64.sub_fin hv fd ?_
    rw [vd]
    calc |a - g| ≤ |a| + |g| := abs_sub _ _
      _ ≤ 2 ^ (129 : ℤ) + 2 ^ (128 : ℤ) := add_le_add hab hgb.le
      _ ≤ 2 ^ (1023 : ℤ) := by
        have h1 : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (129 : ℤ) * 2 = 2 ^ (130 : ℤ) := by
          rw [← zpow_add_one₀ two_ne_zero]; norm_num
        have h3 : (2 : ℝ) ^ (130 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        calc (2 : ℝ) ^ (129 : ℤ) + 2 ^ (128 : ℤ) ≤ 2 ^ (129 : ℤ) * 2 := by linarith only [h1]
          _ = 2 ^ (130 : ℤ) := h2
          _ ≤ 2 ^ (1023 : ℤ) := h3
  refine ⟨fs, ?_⟩
  rw [F64.sub_val fs, vd]
  have ga := F64.onGrid_val hv
  have gg : F64.OnGrid g := by rw [← vd]; exact F64.onGrid_val fd
  rcases lt_trichotomy g 0 with g0 | g0 | g0
  · -- negate both
    have hg' : -g = Model.roundAt fmt (-a) := by rw [Model.roundAt_neg_nearest, hcv]
    obtain ⟨-, h1, h2⟩ := rn_factor2 hg' (by linarith only [g0])
    have := F64.sterbenz (F64.onGrid_neg ga) (F64.onGrid_neg gg) h2 h1
    rw [show a - g = -(-a - -g) by ring, Model.roundAt_neg_nearest, this]
  · rw [g0, sub_zero]; exact F64.roundAt_of_onGrid ga
  · obtain ⟨-, h1, h2⟩ := rn_factor2 hcv g0
    exact F64.sterbenz ga gg h2 h1

/-- The word of a finite `e` carries the sign of its value. -/
theorem signW_word {e : Binary64} (fe : F64.Fin64 e) :
    F64.SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e)) (F64.val e) := by
  by_cases h0 : F64.val e = 0
  · have hw := F64.toNatBits_lt64 e
    have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e)).toNat = ExecFloat.Binary.toNatBits e := by
      rw [BitVec.toNat_ofNat]; omega
    have hm := F64.and_mask (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e))
    rw [ht] at hm
    have hz : ExecFloat.Binary.toNatBits e % 2 ^ 63 = 0 := by
      by_contra h; exact (F64.val_word_sign e fe).2.2.1 h h0
    refine ⟨fun _ => h0, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;>
      exact BitVec.eq_of_toNat_eq (by rw [hm, hz]; rfl)
  · exact F64.signW_of_val fe h0 id id

/-! ## The binary32 neighbours of a negative value -/

private theorem neg_bits {c : Binary32} (h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits c) :
    ExecFloat.Binary.toNatBits (-c) = ExecFloat.Binary.toNatBits c - 2 ^ 31 := by
  have hw := bits32_lt c
  rw [← ofNatBits_xor_sign c]
  set M := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 0x80000000#32 with hM
  have hMt : M.toNat = ExecFloat.Binary.toNatBits c - 2 ^ 31 := by
    rw [hM, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) = M ^^^ 0x80000000#32 := by
    rw [xor_sign_eq_add M (by omega), hM]; bv_omega
  rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, hMt, bits_lt32 _ (by omega)]

private theorem pos_neg_bits {c : Binary32} (h : ExecFloat.Binary.toNatBits c < 2 ^ 31) :
    ExecFloat.Binary.toNatBits (-c) = ExecFloat.Binary.toNatBits c + 2 ^ 31 := by
  rw [← ofNatBits_xor_sign c]
  have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) ^^^ 0x80000000#32).toNat =
      ExecFloat.Binary.toNatBits c + 2 ^ 31 := by
    rw [xor_sign_eq_add _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_add, BitVec.toNat_ofNat]
    have : (0x80000000#32).toNat = 2 ^ 31 := rfl
    rw [this]; omega
  rw [e, bits_lt32 _ (by omega)]

/-- A word of a negative finite value has its sign bit. -/
theorem word_neg {c : Binary32} (hc : Fin32 c) (h0 : val c < 0) :
    2 ^ 31 ≤ ExecFloat.Binary.toNatBits c := by
  by_contra h
  exact absurd ((val_word_sign c hc).1 (by omega)) (not_le.2 h0)

set_option maxRecDepth 8000 in
/-- **The next binary32 above a negative one**: its word minus one. -/
theorem next_neg {c : Binary32} (hc : Fin32 c) (h0 : val c < 0) :
    Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ∧
      val c < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ∧
      ∀ z : Binary32, Fin32 z → val c < val z →
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ≤ val z := by
  have ws := word_neg hc h0
  have hw := bits32_lt c
  have fp := neg_fin hc
  have vp : val (-c) = -val c := val_neg hc
  obtain ⟨fP, -, lP, aP⟩ := prev_spec (c := -c) (.inl ⟨fp, by rw [vp]; linarith only [h0]⟩)
  rw [neg_bits ws] at fP lP aP
  set P : Binary32 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 2 ^ 31 - 1)
  have bP : ExecFloat.Binary.toNatBits P = ExecFloat.Binary.toNatBits c - 2 ^ 31 - 1 :=
    bits_lt32 _ (by omega)
  have hn : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits P) ^^^ 0x80000000#32).toNat =
      ExecFloat.Binary.toNatBits c - 1 := by
    rw [xor_sign_eq_add _ (by rw [BitVec.toNat_ofNat, bP]; omega), BitVec.toNat_add,
      BitVec.toNat_ofNat, bP]
    have : (0x80000000#32).toNat = 2 ^ 31 := rfl
    rw [this]
    have h31 : ExecFloat.Binary.toNatBits c % 2 ^ 31 ≠ 0 := fun h =>
      absurd ((val_word_sign c hc).2.2.2 h) h0.ne
    generalize ExecFloat.Binary.toNatBits c = w at ws hw h31 ⊢
    omega
  have eN : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) = -P := by
    rw [← ofNatBits_xor_sign P, hn]
  rw [eN, val_neg fP]
  refine ⟨neg_fin fP, by linarith only [lP fp, vp], fun z hz hcz => ?_⟩
  have := aP (-z) (neg_fin hz) (.inr (by rw [val_neg hz, vp]; linarith only [hcz]))
  rw [val_neg hz] at this
  linarith only [this]

set_option maxRecDepth 8000 in
/-- **The next binary32 below a negative one**: its word plus one, `-∞` below the least. -/
theorem prev_neg {c : Binary32} (hc : Fin32 c) (h0 : val c < 0) :
    ((ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) = ninf ∨
      (Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) ∧
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) < val c)) ∧
      ∀ z : Binary32, Fin32 z → val z < val c →
        Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) ∧
        val z ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) := by
  have ws := word_neg hc h0
  have hw := bits32_lt c
  have fp := neg_fin hc
  have vp : val (-c) = -val c := val_neg hc
  obtain ⟨n1, n2⟩ := next_spec (c := -c) fp (by rw [vp]; linarith only [h0])
  rw [neg_bits ws] at n1 n2
  set N : Binary32 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 2 ^ 31 + 1)
  have hfw := (fin_iff_word (-c)).1 fp
  rw [neg_bits ws] at hfw
  have bN : ExecFloat.Binary.toNatBits N = ExecFloat.Binary.toNatBits c - 2 ^ 31 + 1 :=
    bits_lt32 _ (by omega)
  have hn : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits N) ^^^ 0x80000000#32).toNat =
      ExecFloat.Binary.toNatBits c + 1 := by
    rw [xor_sign_eq_add _ (by rw [BitVec.toNat_ofNat, bN]; omega), BitVec.toNat_add,
      BitVec.toNat_ofNat, bN]
    have : (0x80000000#32).toNat = 2 ^ 31 := rfl
    rw [this]
    have hne : ExecFloat.Binary.toNatBits c ≠ 2 ^ 32 - 1 := by
      intro h; rw [h] at hfw; exact hfw (by norm_num)
    show ((ExecFloat.Binary.toNatBits c - 2 ^ 31 + 1) % 2 ^ 32 + 2 ^ 31) % 2 ^ 32 =
      ExecFloat.Binary.toNatBits c + 1
    have hw' : ExecFloat.Binary.toNatBits c < 2 ^ 32 := hw
    have ws' : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits c := ws
    omega
  have eN : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) = -N := by
    rw [← ofNatBits_xor_sign N, hn]
  rw [eN]
  refine ⟨?_, fun z hz hzc => ?_⟩
  · rcases n1 with n1 | ⟨fN, lN⟩
    · left; rw [n1]; decide
    · right; refine ⟨neg_fin fN, ?_⟩
      rw [val_neg fN]; linarith only [lN, vp]
  · obtain ⟨fN, lN⟩ := n2 (-z) (neg_fin hz) (by rw [val_neg hz, vp]; linarith only [hzc])
    refine ⟨neg_fin fN, ?_⟩
    rw [val_neg fN]; rw [val_neg hz] at lN; linarith only [lN]

/-! ## Enclosures from a neighbour -/

/-- `[c, N]` with `N` the next binary32 above `c`, when `f` lies between `c` and every binary32
above `c`. -/
theorem encl_up {c N : Binary32} {f : ℝ} (hc : Fin32 c)
    (hN1 : N = pinf ∨ (Fin32 N ∧ val c < val N))
    (hN2 : ∀ z : Binary32, Fin32 z → val c < val z → Fin32 N ∧ val N ≤ val z)
    (h1 : val c ≤ f) (h2 : ∀ z : Binary32, Fin32 z → val c < val z → f ≤ val z) :
    Encl c N f := by
  refine ⟨.inr ⟨hc, h1⟩, ?_, fun z hz hlo hhi => ?_⟩
  · rcases hN1 with hN1 | ⟨fN, lN⟩
    · exact .inl hN1
    · exact .inr ⟨fN, h2 N fN lN⟩
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ hc) (by decide)
    obtain ⟨fN, lN⟩ := hN2 z hz hlo
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fN) (by decide)
    · linarith only [lN, hhi]

/-- `[N, c]` with `N` the next binary32 below `c`. -/
theorem encl_dn {c N : Binary32} {f : ℝ} (hc : Fin32 c)
    (hN1 : N = ninf ∨ (Fin32 N ∧ val N < val c))
    (hN2 : ∀ z : Binary32, Fin32 z → val z < val c → Fin32 N ∧ val z ≤ val N)
    (h1 : f ≤ val c) (h2 : ∀ z : Binary32, Fin32 z → val z < val c → val z ≤ f) :
    Encl N c f := by
  refine ⟨?_, .inr ⟨hc, h1⟩, fun z hz hlo hhi => ?_⟩
  · rcases hN1 with hN1 | ⟨fN, lN⟩
    · exact .inl hN1
    · exact .inr ⟨fN, h2 N fN lN⟩
  · rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ hc) (by decide)
    obtain ⟨fN, lN⟩ := hN2 z hz hhi
    rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fN) (by decide)
    · linarith only [lN, hlo]

/-! ## Where `f` lies, from `v` and `c = RN32(v)` -/

/-- **Above `c`**: for `v > c`, `f` is at least `c` and at most every binary32 above `c`. -/
private theorem side_up {a f b : ℝ} {c : Binary32} (hc : Fin32 c) (hcv : val c = Model.roundAt fmt a)
    (hac : val c < a) (hb : |a - f| ≤ b)
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    val c ≤ f ∧ ∀ z : Binary32, Fin32 z → val c < val z → f ≤ val z := by
  by_cases hf : val c = f
  · exact ⟨hf.le, fun z _ h => hf ▸ h.le⟩
  have hcf : b < |val c - f| := by
    by_contra h; exact hf (hp c hc (not_lt.1 h))
  have hb' := abs_le.1 hb
  have h1 : val c ≤ f := by
    by_contra h
    rw [not_le] at h
    rw [abs_of_pos (by linarith only [h])] at hcf
    linarith only [hcf, hb'.1, hb'.2, hac]
  refine ⟨h1, fun z hz hcz => ?_⟩
  by_contra h
  rw [not_le] at h
  by_cases hza : val z ≤ a
  · have hn := round_nearest (onGrid_val hz) a
    rw [← hcv, abs_of_neg (by linarith only [hac]), abs_of_nonpos (by linarith only [hza])] at hn
    linarith only [hn, hcz]
  · rw [not_le] at hza
    have := hp z hz (by rw [abs_of_neg (by linarith only [h])]; linarith only [hb'.1, hb'.2, hza])
    linarith only [this, h]

/-- **Below `c`**: for `v < c`, `f` is at most `c` and at least every binary32 below `c`. -/
private theorem side_dn {a f b : ℝ} {c : Binary32} (hc : Fin32 c) (hcv : val c = Model.roundAt fmt a)
    (hac : a < val c) (hb : |a - f| ≤ b)
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    f ≤ val c ∧ ∀ z : Binary32, Fin32 z → val z < val c → val z ≤ f := by
  by_cases hf : val c = f
  · exact ⟨hf.ge, fun z _ h => hf ▸ h.le⟩
  have hcf : b < |val c - f| := by
    by_contra h; exact hf (hp c hc (not_lt.1 h))
  have hb' := abs_le.1 hb
  have h1 : f ≤ val c := by
    by_contra h
    rw [not_le] at h
    rw [abs_of_neg (by linarith only [h])] at hcf
    linarith only [hcf, hb'.1, hb'.2, hac]
  refine ⟨h1, fun z hz hzc => ?_⟩
  by_contra h
  rw [not_le] at h
  by_cases hza : a ≤ val z
  · have hn := round_nearest (onGrid_val hz) a
    rw [← hcv, abs_of_pos (by linarith only [hac]), abs_of_nonneg (by linarith only [hza])] at hn
    linarith only [hn, hzc]
  · rw [not_le] at hza
    have := hp z hz (by rw [abs_of_pos (by linarith only [h])]; linarith only [hb'.1, hb'.2, hza])
    linarith only [this, h]

/-! ## The ends, without a branch -/

/-- The ends from a binary64 kernel value `v`. -/
def tailF (v : Binary64) : Binary32 × Binary32 × Unit :=
  let c := F64.rndF v
  let we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF c))
  let wc := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)
  let nz := ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
  let dn := (nz + (we >>> 63)) >>> 1
  let m := 0#32 - (wc >>> 31)
  (ExecFloat.Binary.ofNatBits (wc - ((dn.setWidth 32 ^^^ m) - m)).toNat,
    ExecFloat.Binary.ofNatBits (wc + (((nz - dn).setWidth 32 ^^^ m) - m)).toNat, ())

/-- The steps of `tailF` for a nonnegative `c` (no sign bit) and a negative one. -/
theorem neg_steps (wc d : BitVec 32) (hd : d = 0 ∨ d = 1) :
    (wc.toNat < 2 ^ 31 → (d ^^^ (0#32 - (wc >>> 31))) - (0#32 - (wc >>> 31)) = d) ∧
      (2 ^ 31 ≤ wc.toNat → (d ^^^ (0#32 - (wc >>> 31))) - (0#32 - (wc >>> 31)) = 0 - d) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs : wc >>> 31 = 0 := by bv_omega
    rw [hs]; rcases hd with rfl | rfl <;> decide
  · have hs : wc >>> 31 = 1 := by bv_omega
    rw [hs]; rcases hd with rfl | rfl <;> decide

theorem word32_eq (c : Binary32) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat : Binary32) = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bits32_lt c), ExecFloat.Binary.ofNatBits_toNatBits]

theorem word32_add_one {w : ℕ} (hw : w + 1 < 2 ^ 32) : (BitVec.ofNat 32 w + 1).toNat = w + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]; omega

theorem word32_sub_one {w : ℕ} (h0 : 0 < w) (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w - 1).toNat = w - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl]; omega

set_option maxRecDepth 8000 in
/-- **The ends enclose `f`**: when the kernel value `v` is within `b` of `f`, no binary32 other than
`f` lies within `b` of `f`, and `RN32(v)` is finite and nonzero unless `v` is zero. -/
theorem tail_encl {v : Binary64} {f b : ℝ} (hv : F64.Fin64 v) (hc : Fin32 (F64.rndF v))
    (hcv : val (F64.rndF v) = Model.roundAt fmt (F64.val v))
    (h0 : F64.val v = 0 ∨ val (F64.rndF v) ≠ 0) (hb : |F64.val v - f| ≤ b)
    (hp : ∀ y : Binary32, Fin32 y → |val y - f| ≤ b → val y = f) :
    Encl (tailF v).1 (tailF v).2.1 f := by
  unfold tailF
  dsimp only
  obtain ⟨fe, ve⟩ := sub_rn_exact hv hc hcv
  have se := signW_word fe
  rw [ve] at se
  obtain ⟨s0, sp, sn⟩ := se
  set c := F64.rndF v with hcd
  set we := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (v - F64.extF c)) with hwe
  obtain ⟨t0, tp, tn⟩ := F64.steps we _ (F64.and_mask we)
  have hw := bits32_lt c
  have hwc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨n0, n1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 0 (.inl rfl)
  obtain ⟨p0, p1⟩ := neg_steps (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c)) 1 (.inr rfl)
  rw [hwc] at n0 n1 p0 p1
  by_cases hz : we &&& 0x7fffffffffffffff#64 = 0
  · -- `[c, c]`
    obtain ⟨d0, u0⟩ := t0 hz
    have hcf : val c = f := hp c hc (by rw [show val c = F64.val v by linarith only [s0 hz]]; exact hb)
    have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
    rw [u0, d0, e0]
    by_cases hs : ExecFloat.Binary.toNatBits c < 2 ^ 31
    · rw [n0 hs, sub_zero, add_zero, word32_eq]; exact hcf ▸ encl_self hc
    · rw [n1 (by omega), sub_zero, sub_zero, add_zero, word32_eq]; exact hcf ▸ encl_self hc
  have c0 : val c ≠ 0 := by
    rcases h0 with h0 | h0
    · intro hc0
      apply hz
      by_contra hne
      by_cases hlt : we < 0x8000000000000000#64
      · have := sp hne hlt; rw [h0, hc0] at this; linarith only [this]
      · have := sn hne hlt; rw [h0, hc0] at this; linarith only [this]
    · exact h0
  have e1 : (1 : BitVec 64).setWidth 32 = 1 := rfl
  have e0 : (0 : BitVec 64).setWidth 32 = 0 := rfl
  by_cases hlt : we < 0x8000000000000000#64
  · -- `v > c`: `[c, c⁺]`
    obtain ⟨d0, u1⟩ := tp hz hlt
    obtain ⟨h1, h2⟩ := side_up hc hcv (by linarith only [sp hz hlt]) hb hp
    rw [u1, d0, e0, e1]
    rcases lt_or_gt_of_ne c0 with cn | cp
    · have ws := word_neg hc cn
      rw [n1 ws, p1 ws, sub_zero, sub_zero, word32_eq]
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - 1 by bv_omega,
        word32_sub_one (by omega) hw]
      obtain ⟨fN, lN, aN⟩ := next_neg hc cn
      exact encl_up hc (.inr ⟨fN, lN⟩) (fun z hz hcz => ⟨fN, aN z hz hcz⟩) h1 h2
    · obtain ⟨w0, w1⟩ := word_pos hc cp
      rw [n0 (by omega), p0 (by omega), sub_zero, word32_eq, word32_add_one (by omega)]
      obtain ⟨a1, a2⟩ := next_spec hc cp
      exact encl_up hc a1 a2 h1 h2
  · -- `v < c`: `[c⁻, c]`
    obtain ⟨d1, u0⟩ := tn hz hlt
    obtain ⟨h1, h2⟩ := side_dn hc hcv (by linarith only [sn hz hlt]) hb hp
    rw [u0, d1, e0, e1]
    rcases lt_or_gt_of_ne c0 with cn | cp
    · have ws := word_neg hc cn
      rw [n1 ws, p1 ws, sub_zero, add_zero, word32_eq]
      rw [show BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) - (0 - 1) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits c) + 1 by bv_omega,
        word32_add_one (by
        have h1 := (fin_iff_word c).1 hc; have h2 := bits32_lt c
        generalize ExecFloat.Binary.toNatBits c = w at h1 h2 ⊢; omega)]
      obtain ⟨a1, a2⟩ := prev_neg hc cn
      exact encl_dn hc a1 a2 h1 h2
    · obtain ⟨w0, w1⟩ := word_pos hc cp
      rw [n0 (by omega), p0 (by omega), add_zero, word32_eq, word32_sub_one w0 hw]
      obtain ⟨fP, -, lP, aP⟩ := prev_spec (.inl ⟨hc, cp⟩)
      exact encl_dn hc (.inr ⟨fP, lP hc⟩) (fun z hz hzc => ⟨fP, aP z hz (.inr hzc)⟩) h1 h2

set_option maxRecDepth 8000 in
/-- Rounding to nearest is nonzero above half the least positive binary32. -/
theorem rn_ne_zero {a : ℝ} (h : 2 ^ (-150 : ℤ) < |a|) : Model.roundAt fmt a ≠ 0 := by
  intro h0
  have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have p := two_zpow_pos (-150 : ℤ)
  have g1 : OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := ⟨1, -149, by simp, by norm_num, le_rfl⟩
  have hn := round_nearest g1 a
  have hn' := round_nearest (onGrid_neg g1) a
  rw [h0, e] at hn hn'
  generalize (2 : ℝ) ^ (-150 : ℤ) = t at *
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases (0 - a) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases abs_cases (2 * t - a) with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;>
    rcases abs_cases (-(2 * t) - a) with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ <;>
    linarith only [h, p, hn, hn', ha, hb, hc, hd, ha', hb', hc', hd']

/-! ## The program -/

open Mathri.IR in
/-- `tailF` as a program, on the binary64 `v` in front of the context. -/
def tailIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  -- c: [c, v, …]
  .note (.rem "Ends [lo, hi] of floats around the double v: c = v rounded to float,") <|
  .note (.rem "we = bits of v - c, whose sign says on which side of c v lies.") <|
  .note (.rem "nz: v != c; dn: v < c; m: all ones if c is negative.") <|
  .note (.rem "lo and hi step the bits of c by 0 or 1 away from or toward zero.") <|
  .let_ "c" (.rnd (v# 0))
  -- we: [we, c, v, …]
  (.let_ "we" (.bits64 (.sub64 (v# 1) (.ext (v# 0))))
  -- wc: [wc, we, c, v, …]
  (.let_ "wc" (.bits (v# 1))
  -- nz: [nz, wc, we, c, v, …]
  (.let_ "nz" (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word 0x7fffffffffffffff#64)) 63)
  -- dn: [dn, nz, wc, we, c, v, …]
  (.let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 2) 63)) 1)
  -- m: [m, dn, nz, wc, we, c, v, …]
  (.let_ "m" (.isub (.word 0#32) (.shr (v# 2) 31))
    (.tcons (.ofBits (.isub (v# 3) (.isub (.xor (.trunc (v# 1)) (v# 0)) (v# 0))))
      (.tcons (.ofBits (.iadd (v# 3) (.isub (.xor (.trunc (.isub (v# 2) (v# 1))) (v# 0)) (v# 0))))
        .tnil)))))))

open Mathri.IR in
theorem tailIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (tailIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = tailF v :=
  rfl

/-! ## Enclosures by a word and its neighbour -/

/-- `[c⁻, c]` for a positive `c`, from `c⁻ ≤ f ≤ c`. -/
theorem encl_prev {c : Binary32} {f : ℝ} (hc : Fin32 c) (c0 : 0 < val c) (h1 : f ≤ val c)
    (h2 : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ≤ f) :
    Encl (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1)) c f := by
  obtain ⟨fP, -, lP, aP⟩ := prev_spec (.inl ⟨hc, c0⟩)
  exact encl_dn hc (.inr ⟨fP, lP hc⟩) (fun z hz hzc => ⟨fP, aP z hz (.inr hzc)⟩) h1
    (fun z hz hzc => (aP z hz (.inr hzc)).trans h2)

/-- `[c, c⁺]` for a positive `c`, from `c ≤ f ≤ c⁺`. -/
theorem encl_next {c : Binary32} {f : ℝ} (hc : Fin32 c) (c0 : 0 < val c) (h1 : val c ≤ f)
    (h2 : f ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32)) :
    Encl c (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) f := by
  obtain ⟨a1, a2⟩ := next_spec hc c0
  exact encl_up hc a1 a2 h1 (fun z hz hcz => h2.trans (a2 z hz hcz).2)

end Mathri.F32
