/-
The front of the fast paths of the binary64 correctly rounded logarithms: a normal `X > 0` is
`2^k·z`, by its word (`Mathri.Log2.l64_red`), and

    v  = fma(z, R[j], -1)            exact
    s  = fma(kk, CH, Lh[j])          exact, kk = k + 1024
    lo = fma(kk, CL, Ll[j])

`lfRed_spec`: `2^-k·X·R = 1 + v`, `log X = k·log 2 - log R + log(1 + v)`, and `s + lo` is the part
without `v`, over `L`: either `s = lo = 0` exactly, for `k = 0` in the interval of `1`, or `|s|·L` is
at least `0.0077`, more than `|v|`, and `s + lo` is within `2^-76·|s|`.
-/
module

public import Mathri.Log.F64.CR.FastEnd
public import Mathri.Log.F64.CR.FastTable
public import Mathri.Log2.F64.P1.Fn
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `kk = k + 1024`. -/
def lfK (x : Binary64) : BitVec 64 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52
/-- The word whose low 7 bits are the index of the interval. -/
def lfI (x : Binary64) : BitVec 64 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45
/-- `z`. -/
def lfZ (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - (lfK x <<< 52)) +
    0x4000000000000000#64)).toNat
def lfV (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (lfZ x) (l64Tab P.R (lfI x)) (d64 wMOne64)
def lfS (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (cvt64F (lfK x)) (d64 P.wCH) (l64Tab P.Lh (lfI x))
def lfLo (P : LFWords) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (cvt64F (lfK x)) (d64 P.wCL) (l64Tab P.Ll (lfI x))

/-! ## The error -/

/-- The tables and constants of an instance in base `b`, `L = log b`. -/
structure LFInst (P : LFWords) (L : ℝ) (Llo Lhi ch cl c0h c0l : ℚ) : Prop where
  hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  dec : (decodes P.wCH ch && decodes P.wCL cl && decodes P.c0h c0h && decodes P.c0l c0l) = true
  base : lfBaseOK Llo Lhi ch cl c0h c0l = true
  tab : lfTabOK Llo Lhi ch cl P.R P.Lh P.Ll = true

/-- What the front gives, for `X` with `k`, `r` and the value `v` of `lfV`. -/
structure LFRed (P : LFWords) (L : ℝ) (X : Binary64) (k : ℤ) (r : ℝ) : Prop where
  hk : (lfK X).toNat = k + 1024
  hk1 : -1022 ≤ k
  hk2 : k ≤ 1024
  fR : Fin64 (l64Tab P.R (lfI X))
  vR : val (l64Tab P.R (lfI X)) = r
  hr0 : 0 < r
  hr1 : r ≤ 3 / 2
  fv : Fin64 (lfV P X)
  hv : |val (lfV P X)| ≤ 23 / 4000
  v0 : val (lfV P X) = 0 ∨ 1 / 2 ^ 60 ≤ |val (lfV P X)|
  hz : 7 / 10 ≤ val X * 2 ^ (-k) ∧ val X * 2 ^ (-k) ≤ 141 / 100
  hX : val X * 2 ^ (-k) * r = 1 + val (lfV P X)
  hlog : Real.log (val X) = k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X))
  fs : Fin64 (lfS P X)
  hsg : ∃ n : ℤ, val (lfS P X) = n * 2 ^ (-42 : ℤ)
  hsb : |val (lfS P X)| ≤ 1100
  flo : Fin64 (lfLo P X)
  hs : (val (lfS P X) = 0 ∧ val (lfLo P X) = 0 ∧ k * Real.log 2 - Real.log r = 0 ∧
      (val (lfV P X) = 0 ∨ 1 / 2 ^ 53 ≤ |val (lfV P X)|)) ∨
    (77 / 10000 ≤ |val (lfS P X)| * L ∧ |val (lfLo P X)| ≤ |val (lfS P X)| / 2 ^ 30 ∧
      |(val (lfS P X) + val (lfLo P X)) * L - (k * Real.log 2 - Real.log r)| ≤
        |val (lfS P X)| / 2 ^ 76)
  -- the parts, for the steps without FMA
  hs0 : val (lfS P X) = 0 → k = 0
  fz : Fin64 (lfZ X)
  vz : val (lfZ X) = val X * 2 ^ (-k)
  hr8 : ∃ b : ℤ, r = b * 2 ^ (-8 : ℤ)
  parts : ∃ ch cl lh ll : ℝ, Fin64 (d64 P.wCH) ∧ val (d64 P.wCH) = ch ∧ Fin64 (d64 P.wCL) ∧
    val (d64 P.wCL) = cl ∧ Fin64 (l64Tab P.Lh (lfI X)) ∧ val (l64Tab P.Lh (lfI X)) = lh ∧
    Fin64 (l64Tab P.Ll (lfI X)) ∧ val (l64Tab P.Ll (lfI X)) = ll ∧
    (∃ n : ℤ, ch = n * 2 ^ (-42 : ℤ)) ∧ 0 ≤ ch ∧ ch ≤ 1 ∧ |cl| ≤ 1 / 2 ^ 42 ∧
    |ll + 1024 * cl| ≤ 1 / 2 ^ 42 ∧ val (lfS P X) = (k + 1024) * ch + lh ∧
    val (lfLo P X) = Model.roundAt fmt ((k + 1024) * cl + ll)

/-- The head and its errors, on real numbers: `K = k`, `lh`, `ll` the entry without `1024·CH`,
`1024·CL`. -/
private theorem red_real {L ch cl lh ll lo S lr K : ℝ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 24 / 10)
    (hch0 : 0 ≤ ch) (hcl : |cl| ≤ 1 / 2 ^ 42) (hC : |(ch + cl) * L - Real.log 2| ≤ 1 / 2 ^ 93)
    (hlh : |lh| * L ≤ 37 / 100) (hll : |ll| ≤ 1 / 2 ^ 42) (hl : |(lh + ll) * L + lr| ≤ 1 / 2 ^ 85)
    (hK : K = 0 ∨ 1 ≤ |K|) (h77 : K = 0 → 77 / 10000 ≤ |lh| * L)
    (hS : S = K * ch + lh) (hlo : |lo - (K * cl + ll)| ≤ |K * cl + ll| / 2 ^ 53 + 1 / 2 ^ 200) :
    77 / 10000 ≤ |S| * L ∧ |lo| ≤ |S| / 2 ^ 30 ∧
      |(S + lo) * L - (K * Real.log 2 - lr)| ≤ |S| / 2 ^ 76 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hk0 := abs_nonneg K
  -- `lo`
  have b1 : |K * cl + ll| ≤ (|K| + 1) / 2 ^ 42 := by
    have := abs_add_le (K * cl) ll
    rw [abs_mul] at this
    have m := mul_le_mul_of_nonneg_left hcl hk0
    linarith only [this, m, hll]
  have b2 : |lo| ≤ (|K| + 1) / 2 ^ 41 := by
    have := abs_sub_abs_le_abs_sub lo (K * cl + ll); linarith only [this, hlo, b1, hk0]
  -- `S`
  have bS : 77 / 10000 ≤ |S| * L ∧ 3 / 10 * |K| ≤ |S| * L := by
    rcases hK with h | h
    · have := h77 h
      rw [hS, h, zero_mul, zero_add, abs_zero]
      exact ⟨this, by linarith only [this]⟩
    · have hchL : 69 / 100 ≤ ch * L := by
        have l2 := Real.log_two_gt_d9
        have h1 := (abs_le.1 hC).1
        have h2 := mul_le_mul_of_nonneg_right ((le_abs_self cl).trans hcl) hL0.le
        linarith only [l2, h1, h2, hL2]
      have h1 := abs_sub_abs_le_abs_sub (K * ch) (-lh)
      rw [abs_neg, sub_neg_eq_add, ← hS, abs_mul, abs_of_nonneg hch0] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hL0.le
      have h3 := mul_le_mul_of_nonneg_left hchL hk0
      constructor <;> linarith only [h2, h3, hlh, h]
  have bS' : 32 / 10000 ≤ |S| ∧ 12 / 100 * |K| ≤ |S| := by
    have h := mul_le_mul_of_nonneg_left hL2 (abs_nonneg S)
    constructor <;> linarith only [h, bS.1, bS.2]
  refine ⟨bS.1, by linarith only [b2, bS'.1, bS'.2], ?_⟩
  have e : (S + lo) * L - (K * Real.log 2 - lr) =
      (lo - (K * cl + ll)) * L + K * ((ch + cl) * L - Real.log 2) + ((lh + ll) * L + lr) := by
    rw [hS]; ring
  rw [e]
  have a1 := abs_add_le ((lo - (K * cl + ll)) * L + K * ((ch + cl) * L - Real.log 2)) ((lh + ll) * L + lr)
  have a2 := abs_add_le ((lo - (K * cl + ll)) * L) (K * ((ch + cl) * L - Real.log 2))
  rw [abs_mul, abs_mul, abs_of_pos hL0] at a2
  have m1 := mul_le_mul (hlo.trans (by linarith only [b1] : _ ≤ (|K| + 1) / 2 ^ 95 + 1 / 2 ^ 200)) hL2
    hL0.le (by positivity)
  have m2 := mul_le_mul_of_nonneg_left hC hk0
  linarith only [a1, a2, m1, m2, hl, bS'.1, bS'.2, hk0]

set_option maxHeartbeats 1000000 in
/-- **The front.** -/
theorem lfRed_spec {P : LFWords} {L : ℝ} {Llo Lhi ch cl c0h c0l : ℚ}
    (hI : LFInst P L Llo Lhi ch cl c0h c0l) {X : Binary64} (hx : Fin64 X)
    (hn : 2 ^ (-1022 : ℤ) ≤ val X) : ∃ (k : ℤ) (r : ℝ), LFRed P L X k r := by
  obtain ⟨hL1, hL2, ⟨nCH, hnCH⟩, hch0, hch1, hcl, hC, -⟩ := lfBase_spec hI.base hI.hL
  have hL0 : 0 < L := by linarith only [hL1]
  have hd := hI.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨d1, d2⟩, -⟩, -⟩ := hd
  obtain ⟨fCH, vCH⟩ := of_decodes d1
  obtain ⟨fCL, vCL⟩ := of_decodes d2
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nl, hnl⟩, hlh, hll, hlog, hzr, hcase, hr8⟩ := lfEntry_spec hE hI.hL
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T (lfI X) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab lfI; rw [hTl, hjj]
  have hzw' : lfZ X = ExecFloat.Binary.ofNatBits zw := by unfold lfZ lfK; rw [hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have hzlo : (zLo j : ℝ) ≤ wordAbs zw := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : wordAbs zw < (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact wordAbs_lt hzwlo hz2
  have hzg : OnGrid (wordAbs zw) := vZ ▸ onGrid_val fZ
  obtain ⟨hv, m, hm⟩ := hzr _ hzg hzlo hzhi
  set z := wordAbs zw with hzd
  have hz0 : (0 : ℝ) < z := by linarith only [zl7, hzlo]
  -- `v`
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  have hvx : val (ExecFloat.Binary.ofNatBits zw : Binary64) *
      val (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) + val (d64 wMOne64) =
        z * r - 1 := by rw [vZ, vR, vm1]; ring
  have hmb : |m| < 2 ^ 53 := by
    have h1 : |(m : ℝ)| * 2 ^ (-60 : ℤ) ≤ 23 / 4000 := by
      rw [← abs_of_pos (two_zpow_pos (-60)), ← abs_mul, ← hm]; exact hv
    have h2 : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
    rw [h2] at h1
    have h3 : |(m : ℝ)| < 2 ^ 53 := by linarith only [h1]
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  have eV : lfV P X = ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits zw)
      (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat) (d64 wMOne64) := by
    unfold lfV; rw [hzw', hTab _ hRl]
  have fv : Fin64 (lfV P X) := by
    rw [eV]; exact fma_fin fZ fR fm1 (big64 (by rw [hvx]; exact hv.trans (by norm_num)))
  have vv : val (lfV P X) = z * r - 1 := by
    have fv' := fv
    rw [eV] at fv' ⊢
    rw [fma_exact fv' (by rw [hvx, hm]; exact onGrid_of_int m _ hmb (by norm_num)), hvx]
  -- `kk`
  have hKn : (lfK X).toNat = q := hkk
  obtain ⟨fkd, vkd⟩ := cvt_small (a := lfK X) (by omega)
  rw [hKn] at vkd
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hqk : (q : ℝ) = k + 1024 := by rw [hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  -- `s`, exact
  have hsx : (q : ℝ) * ch + lh = k * ch + (lh + 1024 * ch) := by rw [hqk]; ring
  have hsn : (q : ℝ) * ch + lh = ((q * nCH + nl : ℤ) : ℝ) * 2 ^ (-42 : ℤ) := by
    rw [hnCH, hnl]; push_cast; ring
  have hlh1 : |(lh : ℝ) + 1024 * ch| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL1 (abs_nonneg ((lh : ℝ) + 1024 * ch))
    linarith only [this, hlh]
  have hsb : |(q : ℝ) * ch + lh| ≤ 1025 := by
    rw [hsx]
    have := abs_add_le ((k : ℝ) * ch) (lh + 1024 * ch)
    rw [abs_mul, abs_of_nonneg hch0] at this
    have h2 := mul_le_mul hkb hch1 hch0 (by norm_num)
    linarith only [this, h2, hlh1]
  have eS : lfS P X = ExecFloat.Binary.fma (cvt64F (lfK X)) (d64 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) := by unfold lfS; rw [hTab _ hLhl]
  have fs : Fin64 (lfS P X) := by
    rw [eS]; exact fma_fin fkd fCH fLh (big64 (by rw [vkd, vCH, vLh]; exact hsb.trans (by norm_num)))
  have vs : val (lfS P X) = q * ch + lh := by
    have fs' := fs
    rw [eS] at fs' ⊢
    rw [fma_exact fs' ?_, vkd, vCH, vLh]
    rw [vkd, vCH, vLh, hsn]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    rw [hsn, abs_mul, abs_of_pos (two_zpow_pos (-42))] at hsb
    have h2 : (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 := by norm_num
    rw [h2] at hsb
    have h3 : |((q * nCH + nl : ℤ) : ℝ)| < 2 ^ 53 := by linarith only [hsb]
    rw [← Int.cast_abs] at h3; exact_mod_cast h3
  -- `lo`
  have hlx : (q : ℝ) * cl + ll = k * cl + (ll + 1024 * cl) := by rw [hqk]; ring
  have hlb : |(q : ℝ) * cl + ll| ≤ 1 := by
    rw [hlx]
    have := abs_add_le ((k : ℝ) * cl) (ll + 1024 * cl)
    rw [abs_mul] at this
    have h2 := mul_le_mul hkb hcl (abs_nonneg _) (by norm_num)
    linarith only [this, h2, hll]
  have eLo : lfLo P X = ExecFloat.Binary.fma (cvt64F (lfK X)) (d64 P.wCL)
      (ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat) := by unfold lfLo; rw [hTab _ hLll]
  have flo : Fin64 (lfLo P X) := by
    rw [eLo]; exact fma_fin fkd fCL fLl (big64 (by rw [vkd, vCL, vLl]; exact hlb.trans (by norm_num)))
  have vlo : val (lfLo P X) = Model.roundAt fmt (q * cl + ll) := by
    have flo' := flo
    rw [eLo] at flo' ⊢
    rw [fma_val flo', vkd, vCL, vLl]
  have hXz : val X * 2 ^ (-k) = z := by
    rw [← hzx, mul_assoc, ← zpow_add₀ (by norm_num), show (q : ℤ) - 1024 + -k = 0 by omega, zpow_zero,
      mul_one]
  have hlogX : Real.log (val X) = k * Real.log 2 - Real.log r + Real.log (1 + (z * r - 1)) := by
    rw [← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow,
      show 1 + (z * r - 1) = z * r by ring, Real.log_mul hz0.ne' hr0.ne']
    rw [hkd]; push_cast; ring
  refine ⟨k, r, ⟨by rw [hKn]; omega, by omega, by omega, by rw [hTab _ hRl]; exact fR,
    by rw [hTab _ hRl, vR], hr0, hr1, fv, by rw [vv]; exact hv, ?_,
    by rw [hXz]; exact ⟨zl7.trans hzlo, hzhi.le.trans zh141⟩, by rw [hXz, vv]; ring,
    by rw [vv]; exact hlogX, fs, ⟨_, by rw [vs]; exact hsn⟩, by rw [vs]; exact hsb.trans (by norm_num),
    flo, ?_, ?_, by rw [hzw']; exact fZ, by rw [hzw', vZ, hXz], hr8,
    ⟨ch, cl, lh, ll, fCH, vCH, fCL, vCL, by rw [hTab _ hLhl]; exact fLh, by rw [hTab _ hLhl, vLh],
      by rw [hTab _ hLll]; exact fLl, by rw [hTab _ hLll, vLl], ⟨nCH, hnCH⟩, hch0, hch1, hcl, hll,
      by rw [vs, hqk], by rw [vlo, hqk]⟩⟩⟩
  · rw [vv, hm]
    by_cases h0 : m = 0
    · left; rw [h0]; simp
    · right
      rw [abs_mul, abs_of_pos (two_zpow_pos _), ← Int.cast_abs]
      have h1 : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs h0
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
      linarith only [h1]
  · have hreal := fun h77 => red_real (S := val (lfS P X)) (lo := val (lfLo P X)) (K := k) hL1 hL2 hch0 hcl
      hC hlh hll hlog (by
        by_cases h0 : k = 0
        · left; rw [h0]; norm_num
        · right; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0) h77 (by rw [vs, hsx])
      (by rw [vlo, hlx]; exact rn_err _)
    by_cases h0 : k = 0
    · rcases hcase with ⟨r1, h1, h2⟩ | h77
      · left
        have hk0 : (k : ℝ) = 0 := by rw [h0]; norm_num
        have hR1 : (r : ℝ) = 1 := by rw [r1]; norm_num
        refine ⟨by rw [vs, hsx, hk0, h1]; ring, ?_, by rw [hk0, hR1]; simp, ?_⟩
        · rw [vlo, hlx, hk0, h2, zero_mul, zero_add]; exact roundAt_of_onGrid onGrid_zero
        · rw [vv, hR1, mul_one]
          by_cases hz : z = 1
          · left; rw [hz, sub_self]
          · right; exact near1_grid hzg (by linarith only [zl7, hzlo]) hz
      · right; exact hreal fun _ => h77
    · right; exact hreal fun h => absurd (by exact_mod_cast h) h0
  · intro hs0
    by_contra h0
    have h1 : 69 / 100 ≤ |(k : ℝ)| * ch * L := by
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have h3 : 69 / 100 ≤ ch * L := by
        have l2 := Real.log_two_gt_d9
        have h4 := (abs_le.1 hC).1
        have h5 := mul_le_mul_of_nonneg_right ((le_abs_self (cl : ℝ)).trans hcl) hL0.le
        linarith only [l2, h4, h5, hL2]
      have := mul_le_mul h2 h3 (by norm_num) (abs_nonneg _)
      linarith only [this]
    rw [vs, hsx] at hs0
    have h2 : |(k : ℝ)| * ch = |(lh : ℝ) + 1024 * ch| := by
      have h4 : |(k : ℝ) * ch| = |(k : ℝ)| * ch := by rw [abs_mul, abs_of_nonneg hch0]
      have h5 : (k : ℝ) * ch = -((lh : ℝ) + 1024 * ch) := by linarith only [hs0]
      rw [← h4, h5, abs_neg]
    rw [h2] at h1
    linarith only [h1, hlh]

end Mathri.Log
