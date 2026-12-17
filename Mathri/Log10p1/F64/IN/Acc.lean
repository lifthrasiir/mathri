/-
The accurate paths of the binary64 `log10p1_in`, as models on natural numbers: those of
`log10p1_cr` (`Mathri.Log10p1.F64.CR.Acc`, `…Small`, `…Tiny`) with truncating outputs in place of
the rounding ones. Each gives a strict truncation `z` of `y = log10(1 + x)`
(`Mathri.F64.TruncOK`), whose ends `endsSF(z, bits(z))` enclose `y` strictly, except below
`3·2^-1022`, where it gives the ends itself:

* `|x| ≥ 2^-26` (`lgpAccIn_spec`, `lgpNAccIn_spec`): `log2_in`'s `Mathri.Log2.l64OutTZ` on `T'`,
  within `(2^-120 + 2^-180)·|y|` of `y·2^256` (`lgpTo_err`, `lgpNTo_err`); at
  `Mathri.TMD.log10p1InHardX` the word `Mathri.TMD.log10p1InHardLo`;
* `2^-53 ≤ |x| < 2^-26` (`lgpSIn_spec`): `Mathri.Log2.c64BitsZ` on `N'`, within `2^-160·|y|`
  (`lgpSN_err`);
* `3·2^-1022 ≤ |x| < 2^-53` (`lgpTIn_spec`): `c64BitsZ` on `N`, within `2^-120·|y|`
  (`lgpTN_near`), with the exponent moved by `E - 981` (`tnZ_truncOK`);
* `0 < |x| < 3·2^-1022` (`lgpSubIn_encl`): `|y|` lies below `2^-1020`, on the grid of `2^-1074`,
  within `2^-124·|y|` above `n·Cs·2^-1202` (`lgpTS_near`), so its floor `q` there is that of
  `|y|`: the ends `endsSF(±q, bits(x))` are `[q, q + 1]·2^-1074` or `[-(q + 1), -q]·2^-1074`,
  `[+0, 2^-1074]` and `[-2^-1074, -0]` at `q = 0`.

All under the axiom `Mathri.TMD.log10p1_in_tmd`: no binary64 within `2^-119·|y|` of `y`.
-/
module

public import Mathri.Log10p1.F64.CR.AccSpec
public import Mathri.Log10p1.F64.CR.Small
public import Mathri.Log10p1.F64.CR.TinySub
public import Mathri.Log10p1.F64.CR.TinyNorm
public import Mathri.Log10p1.F64.IN.TMD
public import Mathri.Log10p1.F64.IN.ZOut
public import Mathri.Log1p.F64.IN.AccOut
public import Mathri.F64.EndsS
public import Mathri.F64.Directed
import Mathri.F64.Interval
import Mathri.F64.Abs
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Atan2.F64.IN.GenSpec
import Mathri.Log10.Real

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of the accurate path for `x ≥ 2^-26`: `RZ(log10p1 x)`. -/
def lgpAccIn (D : L64AccData) (w : ℕ) : ℕ :=
  if w = Mathri.TMD.log10p1InHardX then Mathri.TMD.log10p1InHardLo
  else l64OutTZ (lgpTo D w) (arcS w)

/-- The word of the accurate path for `-1 < x ≤ -2^-26`: `RZ(log10p1 x)`. -/
def lgpNAccIn (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (lgpNTo DA D w) (arcS w)

/-- The word of the accurate path for `2^-53 ≤ |x| < 2^-26`: `RZ(log10p1 x)`. -/
def lgpSIn (w : ℕ) : ℕ := c64BitsZ (lgpSN w) (arcS w)

/-- The word of the accurate path for `3·2^-1022 ≤ |x| < 2^-53`: `RZ(log10p1 x)`. -/
def lgpTIn (w : ℕ) : ℕ := c64BitsZ (lgpTN w) (arcS w) + arcE w * 2 ^ 52 - 981 * 2 ^ 52

/-- The word of the accurate path for `0 < |x| < 3·2^-1022`: `±q`, `q = ⌊n·Cs/2^128⌋`. -/
def lgpSubIn (w : ℕ) : ℕ := lgpTn w * iC128s / 2 ^ 128 + w / 2 ^ 63 * 2 ^ 63

/-! ## The axiom -/

/-- The exact cases lie in `[9, 2^53)`: their words in `[0x4022…, 2^63)`. -/
theorem exact_range : ∀ e ∈ Mathri.TMD.log10p1Exact, 0x4022000000000000 ≤ e ∧ e < 2 ^ 63 := by
  decide

/-- **The axiom as a margin around `|y|`**, `y = log10p1 x`. -/
theorem in_far {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h0 : val x ≠ 0)
    (hex : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact)
    (hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1InHardX) :
    ∀ w : Binary64, Fin64 w → |l10p1 (val x)| / 2 ^ 119 < abs (val w - |l10p1 (val x)|) :=
  far_abs (Mathri.TMD.log10p1_in_tmd.1 x hx h1 h0 hex hne)

/-- A margin gives a nonzero `y`. -/
private theorem pos_of_far {Y : ℝ} (h : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 119 < abs (val w - |Y|)) :
    0 < |Y| := by
  obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
  have := h _ f0
  rw [v0, zero_sub, abs_neg, abs_abs] at this
  by_contra hc
  have h0 : |Y| = 0 := le_antisymm (not_lt.1 hc) (abs_nonneg _)
  rw [h0] at this; norm_num at this

/-! ## The exception -/

set_option maxRecDepth 8000 in
/-- **At the exception, `log10p1InHardLo` is a strict truncation**: it and `log10p1InHardHi` are
adjacent around `y`. -/
theorem hard_trunc {v : ℝ}
    (h1 : val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1InHardLo : Binary64) < v)
    (h2 : v < val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1InHardHi : Binary64)) :
    TruncOK (ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1InHardLo : Binary64) v := by
  simp only [Mathri.TMD.log10p1InHardLo, Mathri.TMD.log10p1InHardHi] at h1 h2 ⊢
  set c : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff75f49c6ad3bad with hcd
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x3ff75f49c6ad3bad) (q := 6578694934838189 / 2 ^ 52)
    (by decide +kernel)
  have hb : ExecFloat.Binary.toNatBits c = 0x3ff75f49c6ad3bad :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by decide)
  have c0 : 0 < val c := by rw [vc]; norm_num
  have v0 : 0 < v := c0.trans h1
  obtain ⟨-, hn⟩ := next_spec fc c0
  rw [hb, show 0x3ff75f49c6ad3bad + 1 = 0x3ff75f49c6ad3bae by norm_num] at hn
  refine ⟨fc, mul_pos c0 v0, by rw [abs_of_pos c0, abs_of_pos v0]; exact h1, fun w fw hcw => ?_,
    fun w fw e => ?_⟩
  · rw [abs_of_pos c0] at hcw
    rw [abs_of_pos v0, ← val_abs fw]
    rw [← val_abs fw] at hcw
    exact h2.trans_le (hn _ (abs_fin fw) hcw).2
  · obtain ⟨-, hle⟩ := hn w fw (by rw [e]; exact h1)
    linarith only [hle, h2, e]

/-! ## `|x| ≥ 2^-26` -/

/-- `2^-55 ≤ |y| ≤ 1100` for `|x| ≥ 2^-26`. -/
private theorem lgp_Fb {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    1 / 2 ^ 55 ≤ |l10p1 (val x)| ∧ |l10p1 (val x)| ≤ 1100 := by
  obtain ⟨hL0, hL1⟩ := lgp_L hx h1 hlo
  have hg1 := Mathri.Log10.lg2_gt
  have hg2 := Mathri.Log10.lg2_lt
  have hF : |l10p1 (val x)| = |Real.logb 2 (1 + val x)| * Real.logb 10 2 := by
    rw [lgp_F, abs_mul, abs_of_pos Mathri.Log10.lg2_pos]
  rw [hF]
  constructor
  · nlinarith only [hL0, hg1]
  · nlinarith only [hL1, hg2, abs_nonneg (Real.logb 2 (1 + val x))]

/-- **The accurate path for `x ≥ 2^-26` is a strict truncation of `log10p1 x`** (axiom
`Mathri.TMD.log10p1_in_tmd`), off the exact cases. -/
theorem lgpAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) (hex : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact) :
    lgpAccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lgpAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (l10p1 (val x)) := by
  have h1 : -1 < val x := by linarith only [hpos]
  unfold lgpAccIn
  by_cases hh : ExecFloat.Binary.toNatBits x = Mathri.TMD.log10p1InHardX
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
    have hx' : x = ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1InHardX := by
      rw [← hh, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨-, e1, e2⟩ := Mathri.TMD.log10p1_in_tmd
    rw [hx']
    exact ⟨by unfold Mathri.TMD.log10p1InHardLo; norm_num, hard_trunc e1 e2⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
  obtain ⟨hs, hT⟩ := lgpTo_err hI hD hx hlo hpos
  obtain ⟨hYl, hY⟩ := lgp_Fb hx h1 hlo
  rw [hs]
  exact outTZ_truncOK119 hY hYl (by simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hT)
    (in_far hx h1 hpos.ne' hex hh)

/-- **The accurate path for `-1 < x ≤ -2^-26` is a strict truncation of `log10p1 x`** (axiom
`Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpNAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    lgpNAccIn DA D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lgpNAccIn DA D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (l10p1 (val x)) := by
  have hw63 : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra h
    have := (val_word_sign x hx).1 (by omega); linarith only [this, hneg]
  have hex : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact := fun hm => by
    have := (exact_range _ hm).2; omega
  have hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1InHardX := by
    unfold Mathri.TMD.log10p1InHardX; omega
  obtain ⟨hs, hT⟩ := lgpNTo_err hI hD hDA hx hlo hneg h1
  obtain ⟨hYl, hY⟩ := lgp_Fb hx h1 hlo
  unfold lgpNAccIn
  rw [hs]
  exact outTZ_truncOK119 hY hYl (by simp only [↓reduceIte]; exact hT)
    (in_far hx h1 hneg.ne hex hne)

/-! ## `2^-53 ≤ |x| < 2^-26` -/

/-- A word below `2^-26` in magnitude is no exact case and not the exception. -/
private theorem small_ok {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000) :
    ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact ∧
      ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1InHardX := by
  refine ⟨fun hm => ?_, ?_⟩
  · have := exact_range _ hm; omega
  · unfold Mathri.TMD.log10p1InHardX; intro e; rw [e] at h; norm_num at h

/-- **The accurate path for `2^-53 ≤ |x| < 2^-26` is a strict truncation of `log10p1 x`** (axiom
`Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpSIn_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 53 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000) :
    lgpSIn (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lgpSIn (ExecFloat.Binary.toNatBits x)) : Binary64)
        (l10p1 (val x)) := by
  obtain ⟨hE, hN0, hN1⟩ := lgpSN_err hx hlo hhi
  have h1 : -1 < val x := by
    have := neg_abs_le (val x); linarith only [this, hhi]
  have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨hex, hne⟩ := small_ok hw
  have hfar := in_far hx h1 h0 hex hne
  have hF0 := pos_of_far hfar
  set F := l10p1 (val x)
  have hs : |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) *
      ((lgpSN (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 224 * 2 ^ (0 : ℕ)) - F| ≤ |F| / 2 ^ 119 := by
    rw [pow_zero, mul_one, show ∀ a b : ℝ, a * (b / 2 ^ 224) - F = (a * b - F * 2 ^ 224) / 2 ^ 224
      from fun a b => by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 224),
      div_le_iff₀ (by positivity)]
    refine hE.trans ?_
    have : |F| * 2 ^ 224 / 2 ^ 160 ≤ |F| / 2 ^ 119 * 2 ^ 224 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hF0]
    exact this
  have := lpZ_truncOK (k := 0) (by norm_num) hN0 hN1 hs
    (div_lt_self hF0 (by norm_num)) hfar
  unfold lgpSIn
  simpa only [zero_mul, add_zero] using this

/-! ## `3·2^-1022 ≤ |x| < 2^-53` -/

/-- **The accurate path for `3·2^-1022 ≤ |x| < 2^-53` is a strict truncation of `log10p1 x`**
(axiom `Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpTIn_spec {x : Binary64} (hx : Fin64 x)
    (h3 : 3 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h970 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    lgpTIn (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lgpTIn (ExecFloat.Binary.toNatBits x)) : Binary64)
        (l10p1 (val x)) := by
  obtain ⟨⟨hN0, hN1⟩, hE3, hE969, hcl⟩ := lgpTN_near hx h3 h970
  have hle := sp64_abs_le_of hx (c := 970 * 2 ^ 52) (by norm_num) h970
  have hm : max (wordAbs (970 * 2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by unfold wordAbs; norm_num
  have h1 : -1 < val x := by
    have := neg_abs_le (val x); linarith only [this, hle, hm]
  have h0 : val x ≠ 0 := fun h => by
    have := sp64_zero hx h; omega
  obtain ⟨hex, hne⟩ := small_ok (x := x) (by omega)
  have hfar := in_far hx h1 h0 hex hne
  have hF0 := pos_of_far hfar
  unfold lgpTIn
  exact tnZ_truncOK hN0 (hN1.trans (by norm_num)) hE3 (by omega)
    (hcl.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)))
    (div_lt_self hF0 (by norm_num)) hfar

/-! ## `0 < |x| < 3·2^-1022` -/

/-- A grid point is an integer multiple of `2^-1074`. -/
private theorem grid_int' {g : ℝ} (hg : OnGrid g) : ∃ k : ℤ, g = k * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := hg
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- No binary64 lies strictly between `q·2^-1074` and `(q + 1)·2^-1074`. -/
private theorem no_between {q : ℕ} {z : Binary64} (hz : Fin64 z)
    (h1 : (q : ℝ) * 2 ^ (-1074 : ℤ) < val z) (h2 : val z < ((q : ℝ) + 1) * 2 ^ (-1074 : ℤ)) : False := by
  obtain ⟨k, hk⟩ := grid_int' (onGrid_val hz)
  rw [hk] at h1 h2
  have hu : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have a : (q : ℝ) < k := lt_of_mul_lt_mul_right h1 hu.le
  have b : (k : ℝ) < q + 1 := lt_of_mul_lt_mul_right h2 hu.le
  have a' : (q : ℤ) < k := by exact_mod_cast a
  have b' : k < (q : ℤ) + 1 := by exact_mod_cast b
  omega

/-- The grid word `q` and its value. -/
private theorem grid_word {q : ℕ} (hq : q ≤ 2 ^ 53) :
    Fin64 (d64 q) ∧ val (d64 q) = (q : ℝ) * 2 ^ (-1074 : ℤ) := by
  obtain ⟨f, v⟩ := val_ofNatBits_grid false 0 q hq (by norm_num) (Or.inl rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, zero_mul, one_mul, Nat.cast_zero,
    zero_sub] at f v
  exact ⟨f, v⟩

/-- **Between two adjacent grid points of the subnormal range**, `[q, q + 1]·2^-1074` encloses
`s` strictly. -/
theorem enclX_grid {q : ℕ} (hq : q + 1 ≤ 2 ^ 53) {s : ℝ} (h1 : (q : ℝ) * 2 ^ (-1074 : ℤ) < s)
    (h2 : s < ((q : ℝ) + 1) * 2 ^ (-1074 : ℤ)) : EnclX (d64 q) (d64 (q + 1)) s := by
  obtain ⟨f0, v0⟩ := grid_word (q := q) (by omega)
  obtain ⟨f1, v1⟩ := grid_word (q := q + 1) hq
  push_cast at v1
  refine enclX_of ⟨.inr ⟨f0, by rw [v0]; exact h1.le⟩, .inr ⟨f1, by rw [v1]; exact h2.le⟩,
    fun z hz l g => ?_⟩ (fun z hz e => no_between hz (by rw [e]; exact h1) (by rw [e]; exact h2))
    (fun _ _ _ => ?_) (fun hv => absurd hv (not_lt.2 (le_trans (by positivity) h1.le)))
  · rcases l with l | ⟨-, l⟩
    · exact absurd (congrArg ExecFloat.Binary.isFinite l) (by rw [f0]; decide)
    rcases g with g | ⟨-, g⟩
    · exact absurd (congrArg ExecFloat.Binary.isFinite g) (by rw [f1]; decide)
    rw [v0] at l; rw [v1] at g
    exact no_between hz l g
  · unfold signBit d64
    rw [toNatBits_ofNatBits_lt _ (by omega)]
    simp only [decide_eq_false_iff_not, not_le]; omega

/-- The ends of a nonnegative word `q` with a positive sign word `e` of nonzero magnitude. -/
private theorem endsSF_words_pos (wc e : BitVec 64) (hw : wc >>> 63 = 0#64) (he : e >>> 63 = 0#64)
    (h0 : e &&& 0x7fffffffffffffff#64 ≠ 0#64) :
    let nz := ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (e >>> 63)) >>> 1
    let m := 0#64 - (wc >>> 63)
    wc - ((dn ^^^ m) - m) = wc ∧ wc + (((nz - dn) ^^^ m) - m) = wc + 1#64 := by
  intro nz dn m
  have ha : (e &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hn : (e &&& 0x7fffffffffffffff#64).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  simp only [nz, dn, m]
  generalize e &&& 0x7fffffffffffffff#64 = a at ha hn ⊢
  have hnz : (a + 0x7fffffffffffffff#64) >>> 63 = 1#64 := by bv_omega
  rw [hnz, he, hw]
  have c1 : (((1#64 + 0#64) >>> 1 ^^^ (0#64 - 0#64)) - (0#64 - 0#64) : BitVec 64) = 0#64 := by decide
  have c2 : (((1#64 - (1#64 + 0#64) >>> 1) ^^^ (0#64 - 0#64)) - (0#64 - 0#64) : BitVec 64) = 1#64 := by
    decide
  rw [c1, c2]
  exact ⟨BitVec.sub_zero _, rfl⟩

/-- The ends of a negative word with a negative sign word of nonzero magnitude. -/
private theorem endsSF_words_neg (wc e : BitVec 64) (hw : wc >>> 63 = 1#64) (he : e >>> 63 = 1#64)
    (h0 : e &&& 0x7fffffffffffffff#64 ≠ 0#64) :
    let nz := ((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (e >>> 63)) >>> 1
    let m := 0#64 - (wc >>> 63)
    wc - ((dn ^^^ m) - m) = wc + 1#64 ∧ wc + (((nz - dn) ^^^ m) - m) = wc := by
  intro nz dn m
  have ha : (e &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hn : (e &&& 0x7fffffffffffffff#64).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  simp only [nz, dn, m]
  generalize e &&& 0x7fffffffffffffff#64 = a at ha hn ⊢
  have hnz : (a + 0x7fffffffffffffff#64) >>> 63 = 1#64 := by bv_omega
  rw [hnz, he, hw]
  have c1 : (((1#64 + 1#64) >>> 1 ^^^ (0#64 - 1#64)) - (0#64 - 1#64) : BitVec 64) = 0#64 - 1#64 := by
    decide
  have c2 : (((1#64 - (1#64 + 1#64) >>> 1) ^^^ (0#64 - 1#64)) - (0#64 - 1#64) : BitVec 64) = 0#64 := by
    decide
  rw [c1, c2]
  exact ⟨by bv_omega, BitVec.add_zero _⟩

set_option maxRecDepth 10000 in
/-- **`endsSF` on the word `±q`** with the word `e` of `x`, of the same sign and nonzero: the next
word away from zero on one side. -/
theorem endsSF_sub {q : ℕ} (hq : q < 2 ^ 62) {w : ℕ} (hw : w < 2 ^ 64) (h0 : w % 2 ^ 63 ≠ 0) :
    endsSF (d64 (q + w / 2 ^ 63 * 2 ^ 63)) (BitVec.ofNat 64 w) =
      if w < 2 ^ 63 then (d64 q, d64 (q + 1)) else (d64 (q + 1 + 2 ^ 63), d64 (q + 2 ^ 63)) := by
  have hq' : q + w / 2 ^ 63 * 2 ^ 63 < 2 ^ 64 := by omega
  unfold endsSF d64
  simp only
  rw [toNatBits_ofNatBits_lt _ hq']
  have hm : BitVec.ofNat 64 w &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
    apply h0
    rw [show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl] at this
    rw [← Nat.and_two_pow_sub_one_eq_mod]; exact this
  split_ifs with hs
  · obtain ⟨e1, e2⟩ := endsSF_words_pos (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63)) (BitVec.ofNat 64 w)
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega)
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega) hm
    rw [e1, e2]
    have k1 : (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63)).toNat = q := by
      rw [BitVec.toNat_ofNat]; omega
    have k2 : (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63) + 1#64).toNat = q + 1 := by
      rw [BitVec.toNat_add, k1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    rw [k1, k2]
  · obtain ⟨e1, e2⟩ := endsSF_words_neg (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63)) (BitVec.ofNat 64 w)
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega)
      (by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega) hm
    rw [e1, e2]
    have k1 : (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63)).toNat = q + 2 ^ 63 := by
      rw [BitVec.toNat_ofNat]; omega
    have k2 : (BitVec.ofNat 64 (q + w / 2 ^ 63 * 2 ^ 63) + 1#64).toNat = q + 1 + 2 ^ 63 := by
      rw [BitVec.toNat_add, k1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    rw [k1, k2]

set_option maxRecDepth 10000 in
/-- **The accurate path for `0 < |x| < 3·2^-1022`**: the ends `endsSF(±q, bits(x))` enclose
`log10p1 x` strictly (axiom `Mathri.TMD.log10p1_in_tmd`). -/
theorem lgpSubIn_encl {x : Binary64} (hx : Fin64 x)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 3 * 2 ^ 52) (h0 : val x ≠ 0) :
    lgpSubIn (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      EnclX (endsSF (d64 (lgpSubIn (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
        (endsSF (d64 (lgpSubIn (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (l10p1 (val x)) := by
  obtain ⟨hs0, hs1, hy, hz1, hz2, hNlt⟩ := lgpTS_near hx h3 h0
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw := toNatBits_lt64 x
  have hle := sp64_abs_le_of hx (c := 3 * 2 ^ 52) (by norm_num) h3
  have hm : max (wordAbs (3 * 2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by unfold wordAbs; norm_num
  have h1 : -1 < val x := by
    have := neg_abs_le (val x); linarith only [this, hle, hm]
  obtain ⟨hex, hne⟩ := small_ok (x := x) (by omega)
  have hfar := in_far hx h1 h0 hex hne
  set s := |l10p1 (val x)| with hsd
  set N := lgpTn w * iC128s with hNd
  set q := N / 2 ^ 128 with hqd
  have hq53 : q < 2 ^ 53 := by
    rw [hqd, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have hq1 : q * 2 ^ 128 ≤ N := Nat.div_mul_le_self _ _
  have hq2 : N < (q + 1) * 2 ^ 128 := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hu : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have e128 : (2 : ℝ) ^ ((-1074 : ℤ) - (128 : ℕ)) = 2 ^ (-1074 : ℤ) / 2 ^ 128 := by norm_num
  have hqz : (q : ℝ) * 2 ^ (-1074 : ℤ) ≤ N * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) := by
    have : (q : ℝ) * 2 ^ 128 ≤ N := by exact_mod_cast hq1
    rw [e128, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith only [this, hu]
  have hzq : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) < ((q : ℝ) + 1) * 2 ^ (-1074 : ℤ) := by
    have : (N : ℝ) < (q + 1) * 2 ^ 128 := by exact_mod_cast hq2
    rw [e128, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith only [this, hu]
  obtain ⟨fq, vq⟩ := grid_word (q := q) hq53.le
  obtain ⟨fq1, vq1⟩ := grid_word (q := q + 1) hq53
  push_cast at vq1
  have hlo : (q : ℝ) * 2 ^ (-1074 : ℤ) < s := by
    refine lt_of_le_of_ne (hqz.trans hz2) fun e => ?_
    have := hfar _ fq
    rw [vq, e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  have hhi : s < ((q : ℝ) + 1) * 2 ^ (-1074 : ℤ) := by
    by_contra hc
    rw [not_lt] at hc
    have := hfar _ fq1
    rw [vq1, abs_of_nonpos (by linarith only [hc])] at this
    have k : s / 2 ^ 124 < s / 2 ^ 119 := div_lt_div_of_pos_left hs0 (by positivity) (by norm_num)
    have k2 := lt_of_le_of_lt hz1 hzq
    linarith only [this, k2, k]
  have hE := enclX_grid hq53 hlo hhi
  have hsw : w % 2 ^ 63 ≠ 0 := fun e => h0 ((val_word_sign x hx).2.2.2 e)
  refine ⟨by unfold lgpSubIn; omega, ?_⟩
  unfold lgpSubIn
  rw [← hNd, ← hqd, endsSF_sub (by omega) hw hsw]
  have hσ : arcS w = decide (2 ^ 63 ≤ w) := rfl
  split_ifs with hs
  · have : arcS w = false := by rw [hσ]; simp only [decide_eq_false_iff_not, not_le]; exact hs
    rw [hy, this]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hE
  · have : arcS w = true := by rw [hσ]; simp only [decide_eq_true_eq]; omega
    rw [hy, this]; simp only [↓reduceIte, neg_one_mul]
    exact Mathri.Atan2.enclX_neg64 (by omega) (by omega) hE hs0

end Mathri.Log10p1
