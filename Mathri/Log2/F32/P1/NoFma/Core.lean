/-
The fast path of the FMA-free binary32 `log2f_p1` and `logf_p1`: within `2u·|log_b x|`, hence
`2` ulp, on every positive normal `x` (`lqn32Fast_spec`), with no axiom.

With `x = 2^k·z`, `c` the point of the interval of `z` and `w ≈ w* = z/c - 1`
(`Mathri.Log2.lqn32_red`):

* base `2`: `s = k + Lh` exactly, `lo = Ll`, and `t = RN(RN(w·C0h) + …)`, whose first product is
  exact where `c = 1`;
* base `e`: `s = RN(RN(k·CH) + Lh)` exactly, `lo = RN(RN(k·CL) + Ll)`, `t = RN(w + …)`;

and the last steps are common (`Mathri.Log2.lqn32_final`).
-/
module

public import Mathri.Log2.F32.P1.NoFma.Red
import Mathri.Log2.F32.P1.NoFma.Final
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `k·a + b` with `a`, `b` multiples of `2^-16`, `|a| ≤ 1`, `|b| ≤ 0.52`, `|k| ≤ 128`, is a grid
point. -/
private theorem lqn_kgrid {k : ℤ} {a b : ℝ} (hkb : |(k : ℝ)| ≤ 128) (ha : ∃ n : ℤ, a = n / 2 ^ 16)
    (ha1 : |a| ≤ 1) (hb : ∃ n : ℤ, b = n / 2 ^ 16) (hb1 : |b| ≤ 52 / 100) :
    OnGrid ((k : ℝ) * a + b) := by
  obtain ⟨na, rfl⟩ := ha
  obtain ⟨nb, rfl⟩ := hb
  have e : (k : ℝ) * (na / 2 ^ 16) + nb / 2 ^ 16 = ((k * na + nb : ℤ) : ℝ) * 2 ^ (-16 : ℤ) := by
    push_cast; rw [show (2 : ℝ) ^ (-16 : ℤ) = 1 / 2 ^ 16 by norm_num]; ring
  rw [e]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  have hn1 : |(na : ℝ)| ≤ 2 ^ 16 := by
    have : (na : ℝ) = na / 2 ^ 16 * 2 ^ 16 := by field_simp
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16)]
    have := mul_le_mul_of_nonneg_right ha1 (by norm_num : (0 : ℝ) ≤ 2 ^ 16); linarith only [this]
  have hn2 : |(nb : ℝ)| ≤ 52 / 100 * 2 ^ 16 := by
    have : (nb : ℝ) = nb / 2 ^ 16 * 2 ^ 16 := by field_simp
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16)]
    exact mul_le_mul_of_nonneg_right hb1 (by norm_num)
  have : |((k * na + nb : ℤ) : ℝ)| < 2 ^ 24 := by
    push_cast
    have h1 := abs_add_le ((k : ℝ) * na) nb
    rw [abs_mul] at h1
    have h2 := mul_le_mul hkb hn1 (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hn2]
  exact_mod_cast this

/-- `k·a` with `a` a multiple of `2^-16`, `|a| ≤ 1`, `|k| ≤ 128`, is a grid point. -/
private theorem lqn_kgrid0 {k : ℤ} {a : ℝ} (hkb : |(k : ℝ)| ≤ 128) (ha : ∃ n : ℤ, a = n / 2 ^ 16)
    (ha1 : |a| ≤ 1) : OnGrid ((k : ℝ) * a) := by
  have := lqn_kgrid hkb ha ha1 ⟨0, by norm_num⟩ (b := 0) (by norm_num)
  simpa using this

set_option maxHeartbeats 1000000 in
/-- **The fast path in base `2`**. -/
theorem lqn32Fast2_spec {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst true N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lqn32Fast N tab x) ∧
      |val (lqn32Fast N tab x) - Real.log (val x) / baseL true| ≤
        2 * ulp (Real.log (val x) / baseL true) := by
  obtain ⟨j, k, z, lh, ll, hTab, hLhl, hLll, fLh, vLh, fLl, vLl, hnl, hlh, hll, hlam, hr0, hkf,
    hkv, hkb, hzx, hz7, hz141, fW, hwerr, hwm1, hwm2, hws, hcen, hoth⟩ :=
    lqn32_red hI.tab hI.ctab tab h1 h2
  rw [lqn32Fast_eq, hI.hb, hTab _ hLhl, hTab _ hLll]
  simp only [↓reduceIte]
  -- the constants
  have hB := hI.base.base
  simp only [lq32BaseOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨hch, hcl⟩ := hB
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fh, vh⟩ := F32.of_decodes hd.1
  obtain ⟨fl, vl⟩ := F32.of_decodes hd.2
  have hsp := hI.split
  simp only [lqnSplitOK, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsp
  obtain ⟨⟨⟨hsum, hden⟩, hhb⟩, hlb⟩ := hsp
  have cast : ∀ {a b : ℚ}, |a| ≤ b → |(a : ℝ)| ≤ b := fun h => by exact_mod_cast h
  have hhb' := cast hhb; push_cast at hhb'
  -- `s = k + Lh`, exact
  have hsg : OnGrid ((k : ℝ) + lh) := by
    have := lqn_kgrid (a := 1) hkb ⟨2 ^ 16, by norm_num⟩ (by norm_num) hnl hlh
    rwa [mul_one] at this
  have fs := add_fin hkf fLh (big32 (by
    rw [hkv, vLh]; have := abs_add_le (k : ℝ) lh; linarith only [this, hkb, hlh]))
  have vs : val (lqnKf x + ExecFloat.Binary.ofNatBits (N.Lh.getD j 0).toNat) = k * ch + lh := by
    rw [add_val fs, hkv, vLh, hch]; push_cast; rw [mul_one]; exact roundAt_of_onGrid hsg
  -- the tail
  set w := lqnW N tab x
  have hwb : |val w| ≤ 5 / 256 := abs_le.2 ⟨by linarith only [hwm1], hwm2⟩
  obtain ⟨ft, et⟩ := lqnTail2_spec hI.base ⟨fh, vh⟩ ⟨fl, vl⟩ hsum hlb (hhb.trans (by norm_num))
    fW fLl hwb (by rw [vLl]; linarith only [hll])
  rw [vLl] at et
  -- `εA`: the rounding of `w·C0h`, exact where `c = 1`
  have hA : |val w * val (d32 N.c0h)| ≤ 1 := by
    rw [abs_mul, vh]; have := mul_le_mul hwb hhb' (abs_nonneg _) (by norm_num); linarith only [this]
  have fA := mul_fin fW fh (big32 (by linarith only [hA]))
  have eA := mul_err fA
  rw [uη32, vh] at eA
  have hl2 := Real.log_two_lt_d9
  refine lqn32_final hI.base (lqnOne j = true) (κ := 36 / 25) (Elo := 0) hzx hz7 hz141 hkb
    hr0 hlam hwerr hwm1 hwm2 hws
    (fun hc => by obtain ⟨a, b, c, d, e⟩ := hcen hc; exact ⟨by exact_mod_cast a, by exact_mod_cast b, c, d, e⟩)
    (fun hc => hoth (by simpa using hc)) fs vs
    (by rw [hcl]; push_cast; simp) (by positivity) (by linarith only [hll, abs_nonneg (k : ℝ)])
    ?_ ft (fun h0 hlo0 => lqnTail2_zero hI.base fh fl fW fLl h0 (by rw [vLl]; exact hlo0)) et ?_
    (by rw [baseL_true]; linarith only [hl2])
  · -- near `1` with `k = 0`: `lo = 0` and `w·C0h` exact
    intro hc hk0
    obtain ⟨-, hll0, -, vw, n, hn, hnb⟩ := hcen hc
    refine ⟨by rw [hll0]; norm_num, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (c0h : ℝ) = m / 16 := by
      refine ⟨(c0h * 2 ^ 4).num, ?_⟩
      have hq : (((c0h * 2 ^ 4).num : ℚ) : ℝ) = ((c0h * 2 ^ 4 : ℚ) : ℝ) :=
        congrArg _ ((Rat.den_eq_one_iff _).1 hden)
      push_cast at hq; rw [hq]; field_simp; norm_num
    have hmb : |(m : ℝ)| ≤ 24 := by
      have e : (m : ℝ) = c0h * 16 := by rw [hm]; field_simp
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith only [hhb']
    have hg : OnGrid (val w * c0h) := by
      rw [vw, hn, hm]
      have e : (n : ℝ) * 2 ^ (-24 : ℤ) * (m / 16) = ((n * m : ℤ) : ℝ) * 2 ^ (-28 : ℤ) := by
        push_cast
        rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num,
          show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hnb' : |(n : ℝ)| ≤ 2 ^ 19 := by exact_mod_cast hnb
      have : |((n * m : ℤ) : ℝ)| < 2 ^ 24 := by
        push_cast; rw [abs_mul]
        have := mul_le_mul hnb' hmb (abs_nonneg _) (by norm_num); linarith only [this]
      exact_mod_cast this
    rw [mul_val fA, vh]; rw [roundAt_of_onGrid hg, sub_self, abs_zero]
  · -- elsewhere: `|w·C0h| ≤ 1.44·|w|`
    have : |val w * c0h| ≤ 36 / 25 * |val w| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hhb' (abs_nonneg _)
    have h0 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [eA, h0]

set_option maxHeartbeats 1000000 in
/-- **The fast path in base `e`**. -/
theorem lqn32FastE_spec {N : LQN32Words} {ch cl c0 c1 c2 c3 c0h c0l : ℚ}
    (hI : LQN32Inst false N ch cl c0 c1 c2 c3 c0h c0l) (tab : Bool) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lqn32Fast N tab x) ∧
      |val (lqn32Fast N tab x) - Real.log (val x) / baseL false| ≤
        2 * ulp (Real.log (val x) / baseL false) := by
  obtain ⟨j, k, z, lh, ll, hTab, hLhl, hLll, fLh, vLh, fLl, vLl, hnl, hlh, hll, hlam, hr0, hkf,
    hkv, hkb, hzx, hz7, hz141, fW, hwerr, hwm1, hwm2, hws, hcen, hoth⟩ :=
    lqn32_red hI.tab hI.ctab tab h1 h2
  rw [lqn32Fast_eq, hI.hb, hTab _ hLhl, hTab _ hLll]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨fCH, vCH⟩, ⟨fCL, vCL⟩, -⟩ := hI.base.words
  obtain ⟨hnCH, hch0, hch1, hclb, -⟩ := lq32Base_spec hI.base.base
  have hc0 : c0 = 1 := by
    have := hI.split; simpa [lqnSplitOK] using this
  have hchb : |(ch : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith only [hch0], hch1⟩
  -- `s = RN(RN(k·CH) + Lh)`, exact
  have hkch : |(k : ℝ) * ch| ≤ 128 := by
    rw [abs_mul]; have := mul_le_mul hkb hchb (abs_nonneg _) (by norm_num); linarith only [this]
  have fm := mul_fin hkf fCH (big32 (by rw [hkv, vCH]; linarith only [hkch]))
  have vm : val (lqnKf x * d32 N.P.wCH) = k * ch := by
    rw [mul_val fm, hkv, vCH]; exact roundAt_of_onGrid (lqn_kgrid0 hkb hnCH hchb)
  have fs := add_fin fm fLh (big32 (by
    rw [vm, vLh]; have := abs_add_le ((k : ℝ) * ch) lh; linarith only [this, hkch, hlh]))
  have vs : val (lqnKf x * d32 N.P.wCH + ExecFloat.Binary.ofNatBits (N.Lh.getD j 0).toNat) =
      k * ch + lh := by
    rw [add_val fs, vm, vLh]; exact roundAt_of_onGrid (lqn_kgrid hkb hnCH hchb hnl hlh)
  -- `lo = RN(RN(k·CL) + Ll)`
  have hkcl : |(k : ℝ) * cl| ≤ |(k : ℝ)| / 2 ^ 16 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hclb (abs_nonneg (k : ℝ)); linarith only [this]
  have hk0 := abs_nonneg (k : ℝ)
  have fn := mul_fin hkf fCL (big32 (by rw [hkv, vCL]; linarith only [hkcl, hkb]))
  have en := mul_err fn
  rw [uη32, hkv, vCL] at en
  have hkcl' := mul_le_mul_of_nonneg_left hkcl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have bn : |val (lqnKf x * d32 N.P.wCL)| ≤
      (1 + 1 / 2 ^ 24) * (|(k : ℝ)| / 2 ^ 16) + 1 / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (val (lqnKf x * d32 N.P.wCL)) (k * cl)
    linarith only [this, en, hkcl, hkcl', hk0]
  have hnl' : |val (lqnKf x * d32 N.P.wCL) + ll| ≤
      (1 + 1 / 2 ^ 24) * (|(k : ℝ)| / 2 ^ 16) + 1 / 2 ^ 150 + 1 / 2 ^ 17 := by
    have := abs_add_le (val (lqnKf x * d32 N.P.wCL)) ll; linarith only [this, bn, hll]
  obtain ⟨flo, elo⟩ := add_stepN32 fn fLl (B := 1) (by rw [vLl]; linarith only [hnl', hkb, hk0])
    (by norm_num)
  rw [vLl] at elo
  set lo := lqnKf x * d32 N.P.wCL + ExecFloat.Binary.ofNatBits (N.Ll.getD j 0).toNat
  have hlo : |val lo - (k * cl + ll)| ≤ 1 / 2 ^ 24 * (|(k : ℝ)| / 2 ^ 14 + 1 / 2 ^ 15) := by
    have := abs_sub_le (val lo) (val (lqnKf x * d32 N.P.wCL) + ll) (k * cl + ll)
    rw [show val (lqnKf x * d32 N.P.wCL) + ll - (k * cl + ll) =
      val (lqnKf x * d32 N.P.wCL) - k * cl by ring] at this
    have h := mul_le_mul_of_nonneg_left hnl' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, elo, en, h, hkcl', hk0]
  have hlob : |val lo| ≤ |(k : ℝ)| / 2 ^ 15 + 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val lo) (val (lqnKf x * d32 N.P.wCL) + ll)
    have h := mul_le_mul_of_nonneg_left hnl' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, elo, h, hnl', hk0]
  -- the tail
  set w := lqnW N tab x
  have hwb : |val w| ≤ 5 / 256 := abs_le.2 ⟨by linarith only [hwm1], hwm2⟩
  obtain ⟨ft, et⟩ := lqnTailE_spec hI.base hc0 fW flo hwb (by linarith only [hlob, hkb, hk0])
  refine lqn32_final hI.base (lqnOne j = true) (κ := 0) (εA := 0) hzx hz7 hz141 hkb
    hr0 hlam hwerr hwm1 hwm2 hws
    (fun hc => by obtain ⟨a, b, c, d, e⟩ := hcen hc; exact ⟨by exact_mod_cast a, by exact_mod_cast b, c, d, e⟩)
    (fun hc => hoth (by simpa using hc)) fs vs hlo le_rfl hlob
    ?_ ft (fun h0 hlo0 => lqnTailE_zero hI.base fW flo h0 hlo0) et (by norm_num)
    (by rw [baseL_false]; norm_num)
  · -- near `1` with `k = 0`: `lo = 0`
    intro hc hk0
    obtain ⟨-, hll0, -⟩ := hcen hc
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    obtain ⟨f0, v0⟩ := mul0_32 hkf fCL (by rw [hkv, hk0', zero_mul])
    refine ⟨(add0_32 f0 fLl (by rw [v0, vLl, hll0]; norm_num)).2, rfl⟩

end Mathri.Log2
