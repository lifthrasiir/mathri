/-
The quotient of two double-doubles, for `tan = sin / cos`: with `sh + sl ≈ S` and `ch + cl ≈ C`,
each within `37·2^-69` relative (the fast kernel's promise, `c64_fast_rel`) and `|sl|`, `|cl|` no
larger than `2^-12` of `|S|`, `|C|`, we first renormalize both pairs by exact Fast2Sum:

    sh' = sh + sl;   sl' = (sh - sh') + sl      (sh' + sl' = sh + sl, |sl'| ≤ u·|sh + sl| + η)
    ch' = ch + cl;   cl' = (ch - ch') + cl      (ch' + cl' = ch + cl, |cl'| ≤ u·|ch + cl| + η)

then form the quotient with a single division:

    inv = 1 / ch'
    q   = sh' * inv
    t   = fma(-q, ch', sh')                      ≈ sh' - q·ch'
    t2  = fma(-q, cl', t + sl')                  ≈ T = (sh' + sl') - q·(ch' + cl')
    ql  = t2 * inv                               ≈ T / (ch' + cl')

Because `|sl'|`, `|cl'|` are at the ulp level (`2^-53`), every intermediate touches `O(2^-52·|S|)`
and `q + ql` is within `2^-96·|S/C|` of `(sh + sl)/(ch + cl)`, so the total relative error is just
the input pairs' error: `75·2^-69·|S/C|` with FMA (`tq_spec`) and `103·2^-69·|S/C|` without FMA
(`tq_specN`, where `t` uses Dekker's residual `resN` and `t2` uses `fnmaN`), with `|ql| ≤ 2^-48·|S/C|`.
-/
module

public import Mathri.Sin.F64.CR.Fast
public import Mathri.F64.FmaN
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1.0` as a binary64 word. -/
def wTanOne : ℕ := 0x3ff0000000000000

private theorem wTanOne_val :
    Fin64 (ExecFloat.Binary.ofNatBits wTanOne : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wTanOne : Binary64) = 1 := by
  have := of_decodes (w := wTanOne) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The quotient as a binary64 program: `(q, ql)` using Fast2Sum renormalization and one division. -/
def tanQ (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let sh' := sh + sl
  let sl' := sh - sh' + sl
  let ch' := ch + cl
  let cl' := ch - ch' + cl
  let inv := (ExecFloat.Binary.ofNatBits wTanOne : Binary64) / ch'
  let q := sh' * inv
  let t := ExecFloat.Binary.fma (-q) ch' sh'
  let t2 := ExecFloat.Binary.fma (-q) cl' (t + sl')
  (q, t2 * inv)

/-- The quotient with FMA, or without it (`nf`). With FMA it is `tanQ`. -/
def tanQN (nf : Bool) (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let sh' := sh + sl
  let sl' := sh - sh' + sl
  let ch' := ch + cl
  let cl' := ch - ch' + cl
  let inv := (ExecFloat.Binary.ofNatBits wTanOne : Binary64) / ch'
  let q := sh' * inv
  let t := resN nf q ch' sh'
  let t2 := fnmaN nf q cl' (t + sl')
  (q, t2 * inv)

theorem tanQN_false (sh sl ch cl : Binary64) : tanQN false sh sl ch cl = tanQ sh sl ch cl := rfl

/-- A rounding to binary64, with the constants `tq_realG` reads. -/
theorem tq_rnd (z : ℝ) :
    |Model.roundAt fmt z - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := by
  have := roundAt_err z
  rw [u_eq] at this
  linarith [η_le]

/-- A crude bound on a rounded value. -/
theorem rb {x z B : ℝ} (h1 : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200) (h2 : |z| ≤ B) :
    |x| ≤ 2 * B + 1 := by
  have := abs_sub_abs_le_abs_sub x z; linarith [abs_nonneg z]

/-- Exact signed Fast2Sum: when `2^-64 ≤ |a| ≤ 4` and `|b| ≤ |a|/4`, `s = RN(a + b)` and
`e = RN((a - s) + b)` are finite, `s + e = a + b` exactly, and `|e| ≤ u·|a + b| + 2^-200`. -/
private theorem f2s_signed {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : 1 / 2 ^ 64 ≤ |val a|) (ha1 : |val a| ≤ 4) (hba : |val b| ≤ |val a| / 4) :
    Fin64 (a + b) ∧ Fin64 (a - (a + b) + b) ∧
      val (a + b) + val (a - (a + b) + b) = val a + val b ∧
      |val (a - (a + b) + b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have hab1 : |val a + val b| ≤ 5 := by
    have := abs_add_le (val a) (val b); linarith only [this, ha1, hba]
  have fs : Fin64 (a + b) := add_fin fa fb (big (hab1.trans (by norm_num)))
  have es := tq_rnd (val a + val b)
  rw [← add_val fs] at es
  have hηa : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * |val a| := by linarith only [ha0]
  have hab_u : |val a + val b| ≤ 5 / 4 * |val a| := by
    have := abs_add_le (val a) (val b); linarith only [this, hba]
  have es' := abs_le.1 es
  have hb' := abs_le.1 hba
  -- Sterbenz on `a - (a + b)`
  have hd_exact : Model.roundAt fmt (val a - val (a + b)) = val a - val (a + b) := by
    rcases lt_trichotomy (val a) 0 with hn | hz | hp
    · rw [abs_of_neg hn] at hb' hab_u hηa
      have h1 : val (a + b) ≤ -val a / 2 * (-1) := by linarith only [es'.2, hb'.2, hab_u, hηa, hn]
      have h2 : -val (a + b) ≤ 2 * (-val a) := by linarith only [es'.1, hb'.1, hab_u, hηa, hn]
      have h3 : -val a ≤ 2 * (-val (a + b)) := by linarith only [es'.2, hb'.2, hab_u, hηa, hn]
      have st := sterbenz (onGrid_neg (onGrid_val fa)) (onGrid_neg (onGrid_val fs)) h3 h2
      rw [show -val a - -val (a + b) = -(val a - val (a + b)) by ring,
        Model.roundAt_neg_nearest] at st
      linarith only [st]
    · exfalso; rw [hz, abs_zero] at ha0; norm_num at ha0
    · rw [abs_of_pos hp] at hb' hab_u hηa
      have h2 : val (a + b) ≤ 2 * val a := by linarith only [es'.2, hb'.2, hab_u, hηa, hp]
      have h3 : val a ≤ 2 * val (a + b) := by linarith only [es'.1, hb'.1, hab_u, hηa, hp]
      exact sterbenz (onGrid_val fa) (onGrid_val fs) h3 h2
  have hs1 : |val (a + b)| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b); linarith only [this, es, hab1]
  have fd : Fin64 (a - (a + b)) := sub_fin fa fs (big (by
    have := abs_sub (val a) (val (a + b)); linarith only [this, ha1, hs1]))
  have vd : val (a - (a + b)) = val a - val (a + b) := by rw [sub_val fd, hd_exact]
  have hg : OnGrid (val (a - (a + b)) + val b) := by
    rw [vd, show val a - val (a + b) + val b = val a + val b - Model.roundAt fmt (val a + val b) by
      rw [add_val fs]; ring]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  have fe : Fin64 (a - (a + b) + b) := add_fin fd fb (big (by
    rw [vd, show val a - val (a + b) + val b = -(val (a + b) - (val a + val b)) by ring, abs_neg]
    linarith only [es, hab1]))
  have ve : val (a - (a + b) + b) = val a + val b - val (a + b) := by
    rw [add_exact fe hg, vd]; ring
  refine ⟨fs, fe, by linarith only [ve], ?_⟩
  rw [ve, show val a + val b - val (a + b) = -(val (a + b) - (val a + val b)) by ring, abs_neg]
  exact es

set_option maxHeartbeats 1000000 in
/-- **The one-division quotient's error** on normalized pairs `(sh, sl)` and `(ch, cl)`:
`|q + ql - S/C| ≤ (2·δ + 2^-96)·|S/C|` and `|ql| ≤ 2^-48·|S/C|`. -/
private theorem tq_realG {S C δ sh sl ch cl inv q t w P t2 ql : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2 ^ 60)
    (hs : |sh + sl - S| ≤ δ * |S|)
    (hsl : |sl| ≤ 1 / 9007199254740992 * |sh + sl| + 1 / 2 ^ 200)
    (hc : |ch + cl - C| ≤ δ * |C|)
    (hcl : |cl| ≤ 1 / 9007199254740992 * |ch + cl| + 1 / 2 ^ 200)
    (hinv : |inv - 1 / ch| ≤ 1 / 9007199254740992 * |1 / ch| + 1 / 2 ^ 200)
    (hq : |q - sh * inv| ≤ 1 / 9007199254740992 * |sh * inv| + 1 / 2 ^ 200)
    (ht : |t - (-q * ch + sh)| ≤ 1 / 9007199254740992 * |-q * ch + sh| + 1 / 2 ^ 200)
    (hw : |w - (t + sl)| ≤ 1 / 9007199254740992 * |t + sl| + 1 / 2 ^ 200)
    (hP : |P - q * cl| ≤ 1 / 9007199254740992 * |q * cl| + 1 / 2 ^ 200)
    (ht2 : |t2 - (w - P)| ≤ 1 / 9007199254740992 * |w - P| + 1 / 2 ^ 200)
    (hql : |ql - t2 * inv| ≤ 1 / 9007199254740992 * |t2 * inv| + 1 / 2 ^ 200) :
    |q + ql - S / C| ≤ (2 * δ + 1 / 2 ^ 96) * |S / C| ∧ |ql| ≤ 1 / 2 ^ 48 * |S / C| := by
  set a := |S| with ha
  set c := |C| with hcdef
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hClo
  set R := |S / C| with hR
  have hRe : R = a / c := abs_div S C
  have hRc : R * c = a := by rw [hRe]; field_simp
  have hR0 : 0 < R := by rw [hRe]; positivity
  have hRlo : 1 / 2 ^ 61 ≤ R := by
    rw [hRe, le_div_iff₀ hc0]; linarith only [hSlo, hC1]
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * R := by linarith only [hRlo]
  have hηa : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * a := by linarith only [hSlo]
  have hηc : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * c := by linarith only [hClo]
  have hδa : δ * a ≤ 1 / 2 ^ 60 * a := mul_le_mul_of_nonneg_right hδ1 ha0.le
  have hδc : δ * c ≤ 1 / 2 ^ 60 * c := mul_le_mul_of_nonneg_right hδ1 hc0.le
  -- bounds on `sh + sl`, `sl`, `sh`, and `ch + cl`, `cl`, `ch`
  have hSv1 : |sh + sl| ≤ (1 + 1 / 2 ^ 60) * a := by
    have := abs_sub_abs_le_abs_sub (sh + sl) S; linarith only [hs, hδa, this]
  have hsl' : |sl| ≤ 1 / 2 ^ 52 * a := by linarith only [hsl, hSv1, hηa]
  have hsh1 : |sh| ≤ (1 + 1 / 2 ^ 51) * a := by
    have := abs_sub_abs_le_abs_sub sh (-sl); rw [sub_neg_eq_add, abs_neg] at this
    linarith only [hSv1, hsl', this, ha0]
  set Cv := ch + cl with hCv
  have hCv1 : (1 - 1 / 2 ^ 60) * c ≤ |Cv| := by
    have := abs_sub_abs_le_abs_sub C Cv; rw [abs_sub_comm] at this; linarith only [hc, hδc, this]
  have hCv2 : |Cv| ≤ (1 + 1 / 2 ^ 60) * c := by
    have := abs_sub_abs_le_abs_sub Cv C; linarith only [hc, hδc, this]
  have hCv0 : 0 < |Cv| := lt_of_lt_of_le (by positivity) hCv1
  have hCvne : Cv ≠ 0 := abs_pos.1 hCv0
  have hcl' : |cl| ≤ 1 / 2 ^ 52 * c := by linarith only [hcl, hCv2, hηc]
  have hch1 : (1 - 1 / 2 ^ 51) * c ≤ |ch| := by
    have := abs_add_le ch cl; linarith only [hCv1, hcl', this, hc0]
  have hch2 : |ch| ≤ (1 + 1 / 2 ^ 51) * c := by
    have := abs_sub_abs_le_abs_sub ch (-cl); rw [sub_neg_eq_add, abs_neg] at this
    linarith only [hCv2, hcl', this, hc0]
  have hch0 : 0 < |ch| := lt_of_lt_of_le (by positivity) hch1
  have hchne : ch ≠ 0 := abs_pos.1 hch0
  -- `inv ≈ 1 / ch`
  have h1c : 1 ≤ 1 / c := by rw [le_div_iff₀ hc0]; linarith only [hC1]
  have h1ch : |1 / ch| ≤ (1 + 1 / 2 ^ 50) * (1 / c) := by
    rw [abs_div, abs_one, div_le_iff₀ hch0]
    have h1 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 51) := by norm_num
    calc (1 : ℝ) = c * (1 / c) := by field_simp
      _ ≤ (1 + 1 / 2 ^ 50) * (1 - 1 / 2 ^ 51) * c * (1 / c) := by
          have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ c * (1 / c))
          linarith only [this]
      _ = (1 + 1 / 2 ^ 50) * (1 / c) * ((1 - 1 / 2 ^ 51) * c) := by ring
      _ ≤ (1 + 1 / 2 ^ 50) * (1 / c) * |ch| :=
          mul_le_mul_of_nonneg_left hch1 (by positivity)
  have hinv_e : |inv - 1 / ch| ≤ 1 / 2 ^ 52 * (1 / c) := by
    have hη1 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 200 * (1 / c) := by linarith only [h1c]
    linarith only [hinv, h1ch, hη1]
  have hinv1 : |inv| ≤ (1 + 1 / 2 ^ 49) * (1 / c) := by
    have := abs_sub_abs_le_abs_sub inv (1 / ch); linarith only [hinv_e, h1ch, this, h1c]
  -- `q ≈ sh / ch`
  have hQ : |sh / ch| ≤ (1 + 3 / 2 ^ 51) * R := by
    rw [abs_div, div_le_iff₀ hch0]
    have hRc0 : 0 < R * c := mul_pos hR0 hc0
    calc |sh| ≤ (1 + 1 / 2 ^ 51) * a := hsh1
      _ = (1 + 1 / 2 ^ 51) * (R * c) := by rw [hRc]
      _ ≤ (1 + 3 / 2 ^ 51) * (1 - 1 / 2 ^ 51) * (R * c) := by linarith only [hRc0]
      _ = (1 + 3 / 2 ^ 51) * R * ((1 - 1 / 2 ^ 51) * c) := by ring
      _ ≤ (1 + 3 / 2 ^ 51) * R * |ch| := by gcongr
  have hsi_Q : |sh * inv - sh / ch| ≤ 5 / 2 ^ 54 * R := by
    have e : sh * inv - sh / ch = sh * (inv - 1 / ch) := by field_simp
    rw [e, abs_mul]
    calc |sh| * |inv - 1 / ch| ≤ ((1 + 1 / 2 ^ 51) * a) * (1 / 2 ^ 52 * (1 / c)) :=
          mul_le_mul hsh1 hinv_e (abs_nonneg _) (by positivity)
      _ = (1 + 1 / 2 ^ 51) / 2 ^ 52 * R := by rw [hRe]; ring
      _ ≤ 5 / 2 ^ 54 * R := by linarith only [hR0]
  have hsi1 : |sh * inv| ≤ (1 + 1 / 2 ^ 49) * R := by
    have := abs_sub_abs_le_abs_sub (sh * inv) (sh / ch); linarith only [hsi_Q, hQ, this, hR0]
  have hqQ : |q - sh / ch| ≤ 1 / 2 ^ 51 * R := by
    have := abs_sub_le q (sh * inv) (sh / ch)
    linarith only [hq, hsi1, hη, hsi_Q, this, hR0]
  have hq1 : |q| ≤ (1 + 1 / 2 ^ 48) * R := by
    have := abs_sub_abs_le_abs_sub q (sh / ch); linarith only [hqQ, hQ, this, hR0]
  -- `t ≈ -q·ch + sh`
  have ht' : |-q * ch + sh| ≤ 1 / 2 ^ 50 * a := by
    have e : -q * ch + sh = -(ch * (q - sh / ch)) := by field_simp; ring
    rw [e, abs_neg, abs_mul]
    calc |ch| * |q - sh / ch| ≤ ((1 + 1 / 2 ^ 51) * c) * (1 / 2 ^ 51 * R) :=
          mul_le_mul hch2 hqQ (abs_nonneg _) (by positivity)
      _ = (1 + 1 / 2 ^ 51) / 2 ^ 51 * (R * c) := by ring
      _ = (1 + 1 / 2 ^ 51) / 2 ^ 51 * a := by rw [hRc]
      _ ≤ 1 / 2 ^ 50 * a := by linarith only [ha0]
  have htt : |t - (-q * ch + sh)| ≤ 1 / 2 ^ 102 * a := by linarith only [ht, ht', hηa]
  have ht1 : |t| ≤ 1 / 2 ^ 49 * a := by
    have := abs_sub_abs_le_abs_sub t (-q * ch + sh); linarith only [ht', htt, this, ha0]
  -- `w ≈ t + sl`
  have hw1 : |t + sl| ≤ 1 / 2 ^ 48 * a := by
    have := abs_add_le t sl; linarith only [ht1, hsl', this, ha0]
  have hww : |w - (t + sl)| ≤ 1 / 2 ^ 100 * a := by linarith only [hw, hw1, hηa]
  have hw2 : |w| ≤ 1 / 2 ^ 47 * a := by
    have := abs_sub_abs_le_abs_sub w (t + sl); linarith only [hw1, hww, this, ha0]
  -- `t2 ≈ w - q·cl`
  have hqcl : |q * cl| ≤ 1 / 2 ^ 51 * a := by
    rw [abs_mul]
    calc |q| * |cl| ≤ ((1 + 1 / 2 ^ 48) * R) * (1 / 2 ^ 52 * c) :=
          mul_le_mul hq1 hcl' (abs_nonneg _) (by positivity)
      _ = (1 + 1 / 2 ^ 48) / 2 ^ 52 * a := by rw [← hRc]; ring
      _ ≤ 1 / 2 ^ 51 * a := by linarith only [ha0]
  have hPq : |P - q * cl| ≤ 1 / 2 ^ 103 * a := by linarith only [hP, hqcl, hηa]
  have hwP : |w - P| ≤ 1 / 2 ^ 46 * a := by
    have h1 := abs_sub w P
    have h2 := abs_sub_abs_le_abs_sub P (q * cl)
    linarith only [hw2, hqcl, hPq, h1, h2, ha0]
  have ht2w : |t2 - (w - P)| ≤ 1 / 2 ^ 98 * a := by linarith only [ht2, hwP, hηa]
  -- `T = (sh + sl) - q·(ch + cl)` and `|t2 - T|`
  set T := sh + sl - q * Cv with hTd
  have hT1 : |T| ≤ 1 / 2 ^ 49 * a := by
    have e : T = (-q * ch + sh) + sl - q * cl := by rw [hTd, hCv]; ring
    rw [e]
    have h1 := abs_sub ((-q * ch + sh) + sl) (q * cl)
    have h2 := abs_add_le (-q * ch + sh) sl
    linarith only [ht', hsl', hqcl, h1, h2, ha0]
  have ht2T : |t2 - T| ≤ 3 / 2 ^ 99 * a := by
    have e : t2 - T = (t2 - (w - P)) + (w - (t + sl)) + (t - (-q * ch + sh)) + (q * cl - P) := by
      rw [hTd, hCv]; ring
    rw [e]
    have h1 := abs_add_three (t2 - (w - P)) (w - (t + sl)) (t - (-q * ch + sh))
    have h2 := abs_add_le ((t2 - (w - P)) + (w - (t + sl)) + (t - (-q * ch + sh))) (q * cl - P)
    have h3 : |q * cl - P| = |P - q * cl| := abs_sub_comm _ _
    linarith only [htt, hww, ht2w, hPq, h1, h2, h3, ha0]
  -- `inv - 1/Cv`
  have hinvC : |inv - 1 / Cv| ≤ 1 / 2 ^ 50 * (1 / c) := by
    have e : inv - 1 / Cv = (inv - 1 / ch) + cl / (ch * Cv) := by
      have hne : ch + cl ≠ 0 := hCvne
      rw [hCv]; field_simp [hchne, hne]; ring
    have hcl_div : |cl / (ch * Cv)| ≤ 3 / 2 ^ 53 * (1 / c) := by
      rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
      have hc2 : (1 - 1 / 2 ^ 51) * (1 - 1 / 2 ^ 60) * (c * c) ≤ |ch| * |Cv| := by
        have := mul_le_mul hch1 hCv1 (by positivity) (by positivity)
        linarith only [this]
      have h1 : (1 : ℝ) / 2 ^ 52 ≤ 3 / 2 ^ 53 * ((1 - 1 / 2 ^ 51) * (1 - 1 / 2 ^ 60)) := by norm_num
      have hcc : 0 < c := hc0
      calc |cl| ≤ 1 / 2 ^ 52 * c := hcl'
        _ ≤ 3 / 2 ^ 53 * ((1 - 1 / 2 ^ 51) * (1 - 1 / 2 ^ 60)) * c :=
            mul_le_mul_of_nonneg_right h1 hcc.le
        _ = 3 / 2 ^ 53 * (1 / c) * ((1 - 1 / 2 ^ 51) * (1 - 1 / 2 ^ 60) * (c * c)) := by
            field_simp
        _ ≤ 3 / 2 ^ 53 * (1 / c) * (|ch| * |Cv|) :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
    rw [e]
    have := abs_add_le (inv - 1 / ch) (cl / (ch * Cv))
    linarith only [this, hinv_e, hcl_div, h1c]
  -- `t2 * inv ≈ T / Cv`
  have hTC : |T / Cv| ≤ 3 / 2 ^ 50 * R := by
    rw [abs_div, div_le_iff₀ hCv0]
    have hRc0 : 0 < R * c := mul_pos hR0 hc0
    calc |T| ≤ 1 / 2 ^ 49 * a := hT1
      _ = 1 / 2 ^ 49 * (R * c) := by rw [hRc]
      _ ≤ 3 / 2 ^ 50 * (1 - 1 / 2 ^ 60) * (R * c) := by linarith only [hRc0]
      _ = 3 / 2 ^ 50 * R * ((1 - 1 / 2 ^ 60) * c) := by ring
      _ ≤ 3 / 2 ^ 50 * R * |Cv| := mul_le_mul_of_nonneg_left hCv1 (by positivity)
  have hmul : |t2 * inv - T / Cv| ≤ 5 / 2 ^ 99 * R := by
    have e : t2 * inv - T / Cv = (t2 - T) * inv + T * (inv - 1 / Cv) := by field_simp; ring
    rw [e]
    have h1 := abs_add_le ((t2 - T) * inv) (T * (inv - 1 / Cv))
    rw [abs_mul, abs_mul] at h1
    have h2 : |t2 - T| * |inv| ≤ (3 / 2 ^ 99 * (1 + 1 / 2 ^ 49)) * R := by
      calc |t2 - T| * |inv| ≤ (3 / 2 ^ 99 * a) * ((1 + 1 / 2 ^ 49) * (1 / c)) :=
            mul_le_mul ht2T hinv1 (abs_nonneg _) (by positivity)
        _ = 3 / 2 ^ 99 * (1 + 1 / 2 ^ 49) * R := by rw [hRe]; ring
    have h3 : |T| * |inv - 1 / Cv| ≤ 1 / 2 ^ 99 * R := by
      calc |T| * |inv - 1 / Cv| ≤ (1 / 2 ^ 49 * a) * (1 / 2 ^ 50 * (1 / c)) :=
            mul_le_mul hT1 hinvC (abs_nonneg _) (by positivity)
        _ = 1 / 2 ^ 99 * R := by rw [hRe]; ring
    linarith only [h1, h2, h3, hR0]
  have hti : |t2 * inv| ≤ 1 / 2 ^ 48 * R := by
    have := abs_sub_abs_le_abs_sub (t2 * inv) (T / Cv); linarith only [hTC, hmul, this, hR0]
  have hqlT : |ql - T / Cv| ≤ 3 / 2 ^ 98 * R := by
    have := abs_sub (ql - t2 * inv) (T / Cv - t2 * inv)
    rw [show ql - t2 * inv - (T / Cv - t2 * inv) = ql - T / Cv by ring,
      abs_sub_comm (T / Cv)] at this
    linarith only [hql, hti, hη, hmul, this]
  -- the double-double against `S / C`
  have hSC : |(sh + sl) / Cv - S / C| ≤ (2 * δ + 1 / 2 ^ 118) * R := by
    have hC0 : C ≠ 0 := abs_pos.1 hc0
    have e : (sh + sl) / Cv - S / C = ((sh + sl - S) * C - S * (Cv - C)) / (Cv * C) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((sh + sl - S) * C) (S * (Cv - C))
    rw [abs_mul, abs_mul] at h1
    have h2 : |sh + sl - S| * c ≤ δ * (a * c) := by
      have := mul_le_mul_of_nonneg_right hs hc0.le; linarith only [this]
    have h3 : a * |Cv - C| ≤ δ * (a * c) := by
      have := mul_le_mul_of_nonneg_left hc ha0.le; linarith only [this]
    have f1 : (1 - 1 / 2 ^ 60) * (a * c) ≤ R * (|Cv| * c) := by
      have := mul_le_mul_of_nonneg_left hCv1 hR0.le
      have := mul_le_mul_of_nonneg_right this hc0.le
      rw [show R * ((1 - 1 / 2 ^ 60) * c) * c = (1 - 1 / 2 ^ 60) * (a * c) by rw [← hRc]; ring] at this
      linarith only [this]
    have f2 : 2 * δ ≤ (2 * δ + 1 / 2 ^ 118) * (1 - 1 / 2 ^ 60) := by linarith only [hδ0, hδ1]
    have fac : 0 ≤ a * c := by positivity
    have h4 : 2 * δ * (a * c) ≤ (2 * δ + 1 / 2 ^ 118) * ((1 - 1 / 2 ^ 60) * (a * c)) := by
      have := mul_le_mul_of_nonneg_right f2 fac; linarith only [this]
    have h5 : (2 * δ + 1 / 2 ^ 118) * ((1 - 1 / 2 ^ 60) * (a * c)) ≤
        (2 * δ + 1 / 2 ^ 118) * (R * (|Cv| * c)) :=
      mul_le_mul_of_nonneg_left f1 (by linarith only [hδ0])
    linarith only [h1, h2, h3, h4, h5]
  have eT : q + ql - S / C = (ql - T / Cv) + ((sh + sl) / Cv - S / C) := by
    rw [hTd]; field_simp; ring
  constructor
  · rw [eT]
    have := abs_add_le (ql - T / Cv) ((sh + sl) / Cv - S / C)
    linarith only [hqlT, hSC, this, hR0]
  · have := abs_sub_abs_le_abs_sub ql (T / Cv); linarith only [hTC, hqlT, this, hR0]

set_option maxHeartbeats 1000000 in
/-- **The quotient's error**, for the binary64 program with FMA or without (`nf`), parameterized by
the input pair relative error `δ ≤ 51·2^-69`. -/
private theorem tq_specG (nf : Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 51 / 2 ^ 69)
    {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ δ * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ δ * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQN nf sh sl ch cl).1 ∧ Fin64 (tanQN nf sh sl ch cl).2 ∧
      |val (tanQN nf sh sl ch cl).1 + val (tanQN nf sh sl ch cl).2 - S / C| ≤
        (2 * δ + 1 / 2 ^ 96) * |S / C| ∧
      |val (tanQN nf sh sl ch cl).2| ≤ 1 / 2 ^ 48 * |S / C| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have hδS : δ * |S| ≤ 51 / 2 ^ 69 * |S| := mul_le_mul_of_nonneg_right hδ1 (abs_nonneg S)
  have hδC : δ * |C| ≤ 51 / 2 ^ 69 * |C| := mul_le_mul_of_nonneg_right hδ1 (abs_nonneg C)
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have h2 := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hs, hδS, hsl, hS1]
  have bch : |val ch| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (val ch + val cl) C
    have h2 := abs_sub_abs_le_abs_sub (val ch) (-val cl)
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith only [h1, h2, hc, hδC, hcl, hC1]
  have bsh0 : 1 / 2 ^ 62 ≤ |val sh| := by
    have h1 := abs_sub_abs_le_abs_sub S (val sh + val sl); rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val sh) (val sl)
    linarith only [hSlo, hS1, hs, hδS, hsl, h1, h2]
  have bch0 : 1 / 2 ^ 62 ≤ |val ch| := by
    have h1 := abs_sub_abs_le_abs_sub C (val ch + val cl); rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val ch) (val cl)
    linarith only [hClo, hC1, hc, hδC, hcl, h1, h2]
  have hsl_a : |val sl| ≤ |val sh| / 4 := by
    have h1 := abs_sub_abs_le_abs_sub S (val sh + val sl); rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val sh) (val sl)
    linarith only [hs, hδS, hsl, h1, h2, abs_nonneg S]
  have hcl_a : |val cl| ≤ |val ch| / 4 := by
    have h1 := abs_sub_abs_le_abs_sub C (val ch + val cl); rw [abs_sub_comm] at h1
    have h2 := abs_add_le (val ch) (val cl)
    linarith only [hc, hδC, hcl, h1, h2, abs_nonneg C]
  -- Exact Fast2Sum renormalization of `(sh, sl)` and `(ch, cl)`
  obtain ⟨fsh', fsl', esh', bsl'⟩ := f2s_signed fsh fsl (by linarith only [bsh0])
    (by linarith only [bsh]) hsl_a
  obtain ⟨fch', fcl', ech', bcl'⟩ := f2s_signed fch fcl (by linarith only [bch0])
    (by linarith only [bch]) hcl_a
  set sh' := sh + sl
  set sl' := sh - sh' + sl
  set ch' := ch + cl
  set cl' := ch - ch' + cl
  have hs' : |val sh' + val sl' - S| ≤ δ * |S| := by rwa [esh']
  have hc' : |val ch' + val cl' - C| ≤ δ * |C| := by rwa [ech']
  rw [← esh'] at bsl'
  rw [← ech'] at bcl'
  have bsh' : |val sh'| ≤ 2 := by
    have := tq_rnd (val sh + val sl); rw [← add_val fsh'] at this
    have h1 := abs_sub_abs_le_abs_sub (val sh') (val sh + val sl)
    have h2 := abs_sub_abs_le_abs_sub (val sh + val sl) S
    linarith only [this, h1, h2, hs, hδS, hS1]
  have bch' : |val ch'| ≤ 2 := by
    have := tq_rnd (val ch + val cl); rw [← add_val fch'] at this
    have h1 := abs_sub_abs_le_abs_sub (val ch') (val ch + val cl)
    have h2 := abs_sub_abs_le_abs_sub (val ch + val cl) C
    linarith only [this, h1, h2, hc, hδC, hC1]
  have bsh'0 : 1 / 2 ^ 62 ≤ |val sh'| := by
    have := tq_rnd (val sh + val sl); rw [← add_val fsh'] at this
    have h1 := abs_sub_abs_le_abs_sub (val sh + val sl) (val sh'); rw [abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub S (val sh + val sl); rw [abs_sub_comm] at h2
    linarith only [this, h1, h2, hs, hδS, hSlo, hS1]
  have bch'0 : 1 / 2 ^ 62 ≤ |val ch'| := by
    have := tq_rnd (val ch + val cl); rw [← add_val fch'] at this
    have h1 := abs_sub_abs_le_abs_sub (val ch + val cl) (val ch'); rw [abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub C (val ch + val cl); rw [abs_sub_comm] at h2
    linarith only [this, h1, h2, hc, hδC, hClo, hC1]
  have hch'0 : val ch' ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch'0)
  have bsl'1 : |val sl'| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val sh' + val sl') S
    linarith only [bsl', h1, hs', hδS, hS1]
  have bcl'1 : |val cl'| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val ch' + val cl') C
    linarith only [bcl', h1, hc', hδC, hC1]
  unfold tanQN
  dsimp only
  -- `inv = 1 / ch'`
  obtain ⟨f1, v1⟩ := wTanOne_val
  have b1ch : |1 / val ch'| ≤ 2 ^ 62 := by
    rw [abs_div, abs_one, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch'0)]
    linarith only [bch'0]
  have finv : Fin64 ((ExecFloat.Binary.ofNatBits wTanOne : Binary64) / ch') :=
    div_fin f1 fch' hch'0 (big (by rw [v1]; exact b1ch.trans (by norm_num)))
  have einv := tq_rnd (1 / val ch')
  rw [← v1, ← div_val fch' finv, v1] at einv
  have binv := rb einv b1ch
  set inv := (ExecFloat.Binary.ofNatBits wTanOne : Binary64) / ch'
  -- `q = sh' * inv`
  have bsi : |val sh' * val inv| ≤ 2 ^ 65 := by
    rw [abs_mul]
    have := mul_le_mul bsh' binv (abs_nonneg _) (by positivity)
    linarith only [this]
  have fq : Fin64 (sh' * inv) := mul_fin fsh' finv (big (bsi.trans (by norm_num)))
  have eq := tq_rnd (val sh' * val inv)
  rw [← mul_val fq] at eq
  have bq := rb eq bsi
  set q := sh' * inv
  -- `t = resN nf q ch' sh'`
  have bqlo : 1 / 2 ^ 64 ≤ |val q| := by
    have h1b : 3 / 8 ≤ |val inv| := by
      have h1' : 1 / 2 ≤ |1 / val ch'| := by
        rw [abs_div, abs_one, le_div_iff₀ (lt_of_lt_of_le (by norm_num) bch'0)]; linarith only [bch']
      have := abs_sub_abs_le_abs_sub (1 / val ch') (val inv); rw [abs_sub_comm] at this
      linarith only [einv, h1', b1ch, this]
    have h2b : 3 / 2 ^ 65 ≤ |val sh' * val inv| := by
      rw [abs_mul]
      calc (3 : ℝ) / 2 ^ 65 = 1 / 2 ^ 62 * (3 / 8) := by norm_num
        _ ≤ |val sh'| * |val inv| := mul_le_mul bsh'0 h1b (by norm_num) (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub (val sh' * val inv) (val q); rw [abs_sub_comm] at this
    linarith only [eq, h2b, bsi, this]
  have hqch : |val q * val ch' - val sh'| ≤ |val sh'| / 4 := by
    have e1 : val q * val ch' - val sh' =
        (val q - val sh' * val inv) * val ch' + val sh' * ((val inv - 1 / val ch') * val ch') := by
      field_simp; ring
    have h1 : |(val inv - 1 / val ch') * val ch'| ≤ 1 / 2 ^ 52 := by
      rw [abs_mul]
      have h2 := mul_le_mul_of_nonneg_right einv (abs_nonneg (val ch'))
      have e2 : (1 / 9007199254740992 * |1 / val ch'| + 1 / 2 ^ 200) * |val ch'| =
          1 / 9007199254740992 + 1 / 2 ^ 200 * |val ch'| := by
        rw [abs_div, abs_one, add_mul]; field_simp
      linarith only [h2, e2, bch']
    have h2 : |val sh' * val inv * val ch'| ≤ 2 * |val sh'| := by
      have : |val inv * val ch'| ≤ 2 := by
        have := abs_sub_abs_le_abs_sub (val inv * val ch') 1
        rw [show val inv * val ch' - 1 = (val inv - 1 / val ch') * val ch' by field_simp,
          abs_one] at this
        linarith only [this, h1]
      rw [mul_assoc, abs_mul]
      have := mul_le_mul_of_nonneg_left this (abs_nonneg (val sh'))
      linarith only [this]
    have h3 : |(val q - val sh' * val inv) * val ch'| ≤
        1 / 9007199254740992 * (2 * |val sh'|) + 1 / 2 ^ 200 * 2 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right eq (abs_nonneg (val ch'))
      rw [add_mul, mul_assoc, ← abs_mul (val sh' * val inv) (val ch')] at this
      have h2' : 1 / 9007199254740992 * |val sh' * val inv * val ch'| ≤
          1 / 9007199254740992 * (2 * |val sh'|) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      linarith only [this, h2', bch']
    have h4 : |val sh' * ((val inv - 1 / val ch') * val ch')| ≤ |val sh'| * (1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    rw [e1]
    have := abs_add_le ((val q - val sh' * val inv) * val ch')
      (val sh' * ((val inv - 1 / val ch') * val ch'))
    linarith only [this, h3, h4, bsh'0]
  have bt0 : |-val q * val ch' + val sh'| ≤ 2 ^ 68 := by
    have := abs_add_le (-val q * val ch') (val sh')
    rw [abs_mul, abs_neg] at this
    have := mul_le_mul bq bch' (abs_nonneg _) (by positivity)
    linarith only [this, ‹|-val q * val ch' + val sh'| ≤ _›, bsh']
  have b484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 64 := by norm_num
  have b500 : (2 : ℝ) * 2 ^ 65 + 1 ≤ 2 ^ (500 : ℤ) := by norm_num
  obtain ⟨ft, vt⟩ := resN_specS nf fq fch' fsh' (b484.trans bqlo) (bq.trans b500)
    (b484.trans (by linarith only [bch'0])) (by linarith only [bch', b500])
    (by rw [abs_mul]; have := mul_le_mul bq bch' (abs_nonneg _) (by positivity)
        have : (2 * 2 ^ 65 + 1) * 2 ≤ (2 : ℝ) ^ (1000 : ℤ) := by norm_num
        linarith only [‹|val q| * |val ch'| ≤ _›, this])
    (by linarith only [bsh'0]) hqch
  have et := tq_rnd (val sh' - val q * val ch')
  rw [← vt, show val sh' - val q * val ch' = -val q * val ch' + val sh' by ring] at et
  have bt := rb et bt0
  -- `w = t + sl'`
  have bw0 : |val (resN nf q ch' sh') + val sl'| ≤ 2 ^ 70 := by
    have := abs_add_le (val (resN nf q ch' sh')) (val sl'); linarith only [bsl'1, bt, this]
  have fw : Fin64 (resN nf q ch' sh' + sl') := add_fin ft fsl' (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val (resN nf q ch' sh') + val sl')
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  -- `t2 = fnmaN nf q cl' w`
  set w := resN nf q ch' sh' + sl'
  have bqcl : |val q * val cl'| ≤ 2 * 2 ^ 65 + 1 := by
    rw [abs_mul]; have := mul_le_mul bq bcl'1 (abs_nonneg _) (by positivity); linarith only [this]
  obtain ⟨ft2, P, eP, et2⟩ := fnmaN_spec nf fq fcl' fw
    (bqcl.trans (by norm_num)) (bw.trans (by norm_num))
  have eP' := weaken_η eP
  have et2' := weaken_η et2
  have bt20 : |val w - P| ≤ 2 ^ 73 := by
    have h1 := abs_sub (val w) P
    have h2 := abs_le_of_sub eP'
    linarith only [h1, h2, bqcl, bw]
  have bt2 := rb et2' bt20
  -- `ql = t2 * inv`
  set t2 := fnmaN nf q cl' w
  have bql0 : |val t2 * val inv| ≤ 2 ^ 140 := by
    rw [abs_mul]
    have := mul_le_mul bt2 binv (abs_nonneg _) (by positivity)
    linarith only [this]
  have fql : Fin64 (t2 * inv) := mul_fin ft2 finv (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 * val inv)
  rw [← mul_val fql] at eql
  obtain ⟨h1, h2⟩ := tq_realG hSlo hClo hC1 hδ0 (hδ1.trans (by norm_num)) hs' bsl' hc' bcl'
    einv eq et ew eP' et2' eql
  exact ⟨fq, fql, h1, h2⟩

/-- **The quotient's error**, for the binary64 program with FMA or without (`nf`):
within `103·2^-69·|S/C|` and `|ql| ≤ 2^-48·|S/C|`. -/
theorem tq_specN (nf : Bool) {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 51 / 2 ^ 69 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ 51 / 2 ^ 69 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQN nf sh sl ch cl).1 ∧ Fin64 (tanQN nf sh sl ch cl).2 ∧
      |val (tanQN nf sh sl ch cl).1 + val (tanQN nf sh sl ch cl).2 - S / C| ≤
        103 / 2 ^ 69 * |S / C| ∧
      |val (tanQN nf sh sl ch cl).2| ≤ 1 / 2 ^ 48 * |S / C| := by
  obtain ⟨fq, fql, h1, h2⟩ :=
    tq_specG nf (by norm_num) le_rfl fsh fsl fch fcl hSlo hS1 hClo hC1 hs hsl hc hcl
  exact ⟨fq, fql, h1.trans (by have := abs_nonneg (S / C); linarith only [this]), h2⟩

/-- **The quotient's error**, for the binary64 program with FMA:
within `75·2^-69·|S/C|` and `|ql| ≤ 2^-48·|S/C|`. -/
theorem tq_spec {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 37 / 2 ^ 69 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ 37 / 2 ^ 69 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQ sh sl ch cl).1 ∧ Fin64 (tanQ sh sl ch cl).2 ∧
      |val (tanQ sh sl ch cl).1 + val (tanQ sh sl ch cl).2 - S / C| ≤ 75 / 2 ^ 69 * |S / C| ∧
      |val (tanQ sh sl ch cl).2| ≤ 1 / 2 ^ 48 * |S / C| := by
  obtain ⟨fq, fql, h1, h2⟩ :=
    tq_specG false (by norm_num) (by norm_num) fsh fsl fch fcl hSlo hS1 hClo hC1 hs hsl hc hcl
  exact ⟨fq, fql, h1.trans (by have := abs_nonneg (S / C); linarith only [this]), h2⟩

/-! ## Low-latency quotient for faithful `tan_p0` / `tanpi_p0` -/

/-- Low-latency quotient for faithful rounding: `q = sh / ch` starts before `sl` and `cl`. -/
def tanQ0 (sh sl ch cl : Binary64) : Binary64 × Binary64 :=
  let q := sh / ch
  let t := ExecFloat.Binary.fma (-q) ch sh
  let t2 := ExecFloat.Binary.fma (-q) cl (t + sl)
  (q, t2 / (ch + cl))

private theorem tq0_real {S C sh sl ch cl q t w t2 d ql : ℝ}
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |sh + sl - S| ≤ 37 / 2 ^ 69 * |S|) (hsl : |sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |ch + cl - C| ≤ 37 / 2 ^ 69 * |C|) (hcl : |cl| ≤ 1 / 2 ^ 12 * |C|)
    (hq : |q - sh / ch| ≤ 1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200)
    (ht : |t - (-q * ch + sh)| ≤ 1 / 9007199254740992 * |-q * ch + sh| + 1 / 2 ^ 200)
    (hw : |w - (t + sl)| ≤ 1 / 9007199254740992 * |t + sl| + 1 / 2 ^ 200)
    (ht2 : |t2 - (w - q * cl)| ≤ 1 / 9007199254740992 * |w - q * cl| + 1 / 2 ^ 200)
    (hd : |d - (ch + cl)| ≤ 1 / 9007199254740992 * |ch + cl| + 1 / 2 ^ 200)
    (hql : |ql - t2 / d| ≤ 1 / 9007199254740992 * |t2 / d| + 1 / 2 ^ 200) :
    |q + ql - S / C| ≤ 1 / 2 ^ 61 * |S / C| := by
  set a := |S| with ha
  set c := |C| with hcdef
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hClo
  set R := |S / C| with hR
  have hRe : R = a / c := abs_div S C
  have hRc : R * c = a := by rw [hRe]; field_simp
  have hR0 : 0 < R := by rw [hRe]; positivity
  have hRlo : 1 / 2 ^ 61 ≤ R := by rw [hRe, le_div_iff₀ hc0]; linarith only [hSlo, hC1]
  have hη : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * R := by linarith only [hRlo]
  have hηa : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * a := by linarith only [hSlo]
  have hshS : |sh - S| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12) * a := by
    have := abs_sub (sh + sl - S) sl
    rw [show sh + sl - S - sl = sh - S by ring] at this
    linarith only [hs, hsl, this]
  have hchC : |ch - C| ≤ (37 / 2 ^ 69 + 1 / 2 ^ 12) * c := by
    have := abs_sub (ch + cl - C) cl
    rw [show ch + cl - C - cl = ch - C by ring] at this
    linarith only [hc, hcl, this]
  have hsh1 : |sh| ≤ (1 + 1 / 2 ^ 11) * a := by
    have := abs_sub_abs_le_abs_sub sh S; linarith only [hηa, hshS, this]
  have hch1 : (1 - 1 / 2 ^ 11) * c ≤ |ch| := by
    have := abs_sub_abs_le_abs_sub C ch; rw [abs_sub_comm] at this; linarith only [hc0, hchC, this]
  have hch2 : |ch| ≤ (1 + 1 / 2 ^ 11) * c := by
    have := abs_sub_abs_le_abs_sub ch C; linarith only [hchC, hch1, this]
  have hch0 : 0 < |ch| := lt_of_lt_of_le (by positivity) hch1
  have hQ : |sh / ch| ≤ (1 + 1 / 2 ^ 9) * R := by
    rw [abs_div, div_le_iff₀ hch0]
    calc |sh| ≤ (1 + 1 / 2 ^ 11) * a := hsh1
      _ = (1 + 1 / 2 ^ 11) * (R * c) := by rw [hRc]
      _ ≤ (1 + 1 / 2 ^ 9) * R * ((1 - 1 / 2 ^ 11) * c) := by have := mul_pos hR0 hc0; linarith only [this]
      _ ≤ (1 + 1 / 2 ^ 9) * R * |ch| := by gcongr
  have hq1 : |q| ≤ (1 + 1 / 2 ^ 8) * R := by
    have := abs_sub_abs_le_abs_sub q (sh / ch); linarith only [hq, hη, hQ, this]
  have ht' : |-q * ch + sh| ≤ (1 / 9007199254740992 + 1 / 2 ^ 63) * a := by
    have e : -q * ch + sh = -(ch * (q - sh / ch)) := by field_simp [abs_pos.1 hch0]; ring
    rw [e, abs_neg, abs_mul]
    calc |ch| * |q - sh / ch| ≤ |ch| * (1 / 9007199254740992 * |sh / ch| + 1 / 2 ^ 200) := by gcongr
      _ = 1 / 9007199254740992 * |sh| + |ch| * (1 / 2 ^ 200) := by rw [abs_div, mul_add]; field_simp
      _ ≤ (1 / 9007199254740992 + 1 / 2 ^ 63) * a := by linarith only [hC1, hηa, hsh1, hch2]
  have htt : |t - (-q * ch + sh)| ≤ 1 / 2 ^ 104 * a := by linarith only [ht, hηa, ht']
  have ht1 : |t| ≤ 1 / 2 ^ 52 * a := by
    have := abs_sub_abs_le_abs_sub t (-q * ch + sh); linarith only [hηa, ht', htt, this]
  have hw1 : |t + sl| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 52) * a := by
    have := abs_add_le t sl; linarith only [hsl, ht1, this]
  have hww : |w - (t + sl)| ≤ (1 / 2 ^ 65 + 1 / 2 ^ 100) * a := by linarith only [hw, hηa, hw1]
  have hw2 : |w| ≤ (1 / 2 ^ 12 + 1 / 2 ^ 50) * a := by
    have := abs_sub_abs_le_abs_sub w (t + sl); linarith only [hηa, hw1, hww, this]
  have hqcl : |q * cl| ≤ (1 + 1 / 2 ^ 8) / 2 ^ 12 * a := by
    rw [abs_mul]
    calc |q| * |cl| ≤ (1 + 1 / 2 ^ 8) * R * (1 / 2 ^ 12 * c) := by gcongr
      _ = (1 + 1 / 2 ^ 8) / 2 ^ 12 * a := by rw [← hRc]; ring
  have hwP : |w - q * cl| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 18) * a := by
    have := abs_sub w (q * cl); linarith only [hηa, hw2, hqcl, this]
  have ht2w : |t2 - (w - q * cl)| ≤ (1 / 2 ^ 64 + 1 / 2 ^ 70) * a := by linarith only [ht2, hηa, hwP]
  set T := sh + sl - q * (ch + cl) with hT
  have hT1 : |T| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 18) * a := by
    have e : T = (-q * ch + sh) + sl - q * cl := by rw [hT]; ring
    rw [e]
    have := abs_sub ((-q * ch + sh) + sl) (q * cl)
    have := abs_add_le (-q * ch + sh) sl
    linarith
  have ht2T : |t2 - T| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 69) * a := by
    have e : t2 - T = (t2 - (w - q * cl)) + (w - (t + sl)) + (t - (-q * ch + sh)) := by rw [hT]; ring
    rw [e]
    have h1 := abs_add_three (t2 - (w - q * cl)) (w - (t + sl)) (t - (-q * ch + sh))
    linarith only [hηa, htt, hww, ht2w, h1]
  set Cv := ch + cl with hCv
  have hCv1 : (1 - 1 / 2 ^ 62) * c ≤ |Cv| := by
    have := abs_sub_abs_le_abs_sub C Cv; rw [abs_sub_comm] at this; linarith only [hch2, hch0, hc, this]
  have hCv0 : 0 < |Cv| := lt_of_lt_of_le (by positivity) hCv1
  have hdd : |d - Cv| ≤ (1 / 9007199254740992 + 1 / 2 ^ 130) * |Cv| := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 * |Cv| := by linarith only [hClo, hCv1]
    linarith only [hd, this]
  have hd1 : (1 - 1 / 2 ^ 52) * |Cv| ≤ |d| := by
    have := abs_sub_abs_le_abs_sub Cv d; rw [abs_sub_comm] at this; linarith only [hCv0, hdd, this]
  have hd0 : 0 < |d| := lt_of_lt_of_le (by positivity) hd1
  have hdne : d ≠ 0 := abs_pos.1 hd0
  have hCvne : Cv ≠ 0 := abs_pos.1 hCv0
  have key : a ≤ (1 + 1 / 2 ^ 60) * (R * |Cv|) := by
    have h1 : R * ((1 - 1 / 2 ^ 62) * c) ≤ R * |Cv| := mul_le_mul_of_nonneg_left hCv1 hR0.le
    rw [show R * ((1 - 1 / 2 ^ 62) * c) = (1 - 1 / 2 ^ 62) * a by rw [← hRc]; ring] at h1
    linarith only [hηa, h1]
  have hTC : |T / Cv| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 17) * R := by
    rw [abs_div, div_le_iff₀ hCv0]
    have := mul_le_mul_of_nonneg_left key (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 11 + 1 / 2 ^ 18)
    have := mul_nonneg hR0.le (abs_nonneg Cv)
    linarith
  have hdiv : |t2 / d - T / Cv| ≤ 13 / 2 ^ 66 * R := by
    have e : t2 / d - T / Cv = ((t2 - T) * Cv - T * (d - Cv)) / (d * Cv) := by field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((t2 - T) * Cv) (T * (d - Cv))
    rw [abs_mul, abs_mul] at h1
    have h2 : |t2 - T| * |Cv| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 69) * (a * |Cv|) := by
      have := mul_le_mul_of_nonneg_right ht2T (abs_nonneg Cv); linarith only [this]
    have h3 : |T| * |d - Cv| ≤
        (1 / 2 ^ 11 + 1 / 2 ^ 18) * (1 / 9007199254740992 + 1 / 2 ^ 130) * (a * |Cv|) := by
      have := mul_le_mul hT1 hdd (abs_nonneg _) (by positivity); linarith only [this]
    have f1 : a * |Cv| ≤ (1 + 1 / 2 ^ 60) * (R * |Cv| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right key (abs_nonneg Cv); linarith only [this]
    have f2 : (1 - 1 / 2 ^ 52) * (R * |Cv| * |Cv|) ≤ R * (|d| * |Cv|) := by
      have := mul_le_mul_of_nonneg_right hd1 (mul_nonneg hR0.le (abs_nonneg Cv)); linarith only [this]
    have f0 : 0 ≤ R * |Cv| * |Cv| := by positivity
    linarith only [h1, h2, h3, f1, f2, f0]
  have htd : |t2 / d| ≤ (1 / 2 ^ 11 + 1 / 2 ^ 16) * R := by
    have := abs_sub_abs_le_abs_sub (t2 / d) (T / Cv); linarith only [hη, hTC, hdiv, this]
  have hqlT : |ql - T / Cv| ≤ 9 / 2 ^ 65 * R := by
    have := abs_sub (ql - t2 / d) (T / Cv - t2 / d)
    rw [show ql - t2 / d - (T / Cv - t2 / d) = ql - T / Cv by ring, abs_sub_comm (T / Cv)] at this
    linarith only [hql, hη, hdiv, htd, this]
  have hSC : |(sh + sl) / Cv - S / C| ≤ 75 / 2 ^ 69 * R := by
    have hC0 : C ≠ 0 := abs_pos.1 hc0
    have e : (sh + sl) / Cv - S / C = ((sh + sl - S) * C - S * (Cv - C)) / (Cv * C) := by
      field_simp; ring
    rw [e, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have h1 := abs_sub ((sh + sl - S) * C) (S * (Cv - C))
    rw [abs_mul, abs_mul] at h1
    have h2 : |sh + sl - S| * c ≤ 37 / 2 ^ 69 * (a * c) := by
      have := mul_le_mul_of_nonneg_right hs hc0.le; linarith only [this]
    have h3 : a * |Cv - C| ≤ 37 / 2 ^ 69 * (a * c) := by
      have := mul_le_mul_of_nonneg_left hc ha0.le; linarith only [this]
    have f1 : a * c ≤ (1 + 1 / 2 ^ 60) * (R * |Cv| * c) := by
      have := mul_le_mul_of_nonneg_right key hc0.le; linarith only [this]
    have f0 : 0 ≤ R * |Cv| * c := by positivity
    linarith only [h1, h2, h3, f1, f0]
  have eT : q + ql - S / C = (ql - T / Cv) + ((sh + sl) / Cv - S / C) := by
    rw [hT]; field_simp; ring
  rw [eT]
  have := abs_add_le (ql - T / Cv) ((sh + sl) / Cv - S / C)
  linarith only [hη, hqlT, hSC, this]

/-- **Error bound for the low-latency faithful quotient `tanQ0`.** -/
theorem tq0_spec {sh sl ch cl : Binary64} {S C : ℝ} (fsh : Fin64 sh) (fsl : Fin64 sl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hs : |val sh + val sl - S| ≤ 37 / 2 ^ 69 * |S|) (hsl : |val sl| ≤ 1 / 2 ^ 12 * |S|)
    (hc : |val ch + val cl - C| ≤ 37 / 2 ^ 69 * |C|) (hcl : |val cl| ≤ 1 / 2 ^ 12 * |C|) :
    Fin64 (tanQ0 sh sl ch cl).1 ∧ Fin64 (tanQ0 sh sl ch cl).2 ∧
      |val (tanQ0 sh sl ch cl).1 + val (tanQ0 sh sl ch cl).2 - S / C| ≤ 1 / 2 ^ 61 * |S / C| := by
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 200 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hS1, hsl]
  have bcl : |val cl| ≤ 1 := by linarith only [hC1, hcl]
  have bsh : |val sh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val sh + val sl) S
    have := abs_sub_abs_le_abs_sub (val sh) (-val sl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bch : |val ch| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) C
    have := abs_sub_abs_le_abs_sub (val ch) (-val cl)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have bCv : 1 / 2 ^ 62 ≤ |val ch + val cl| := by
    have := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at this
    linarith only [hClo, hc, this]
  have bch0 : 1 / 2 ^ 63 ≤ |val ch| := by
    have := abs_add_le (val ch) (val cl)
    have hc' := abs_sub_abs_le_abs_sub C (val ch + val cl)
    rw [abs_sub_comm] at hc'
    linarith only [hc, hcl, bCv, this, hc']
  have hch0 : val ch ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bch0)
  have bQ : |val sh / val ch| ≤ 2 ^ 64 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bch0)]
    calc |val sh| ≤ 2 := bsh
      _ = 2 ^ 64 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 64 * |val ch| := by gcongr
  unfold tanQ0
  dsimp only
  have fq : Fin64 (sh / ch) := div_fin fsh fch hch0 (big (bQ.trans (by norm_num)))
  have eq := tq_rnd (val sh / val ch)
  rw [← div_val fch fq] at eq
  have bq := rb eq bQ
  have vnq : val (-(sh / ch)) = -val (sh / ch) := val_neg fq
  have fnq : Fin64 (-(sh / ch)) := neg_fin fq
  have bt0 : |-val (sh / ch) * val ch + val sh| ≤ 2 ^ 67 := by
    have := abs_add_le (-val (sh / ch) * val ch) (val sh)
    rw [abs_mul, abs_neg] at this
    have := mul_le_mul bq bch (abs_nonneg _) (by positivity)
    linarith
  have ft : Fin64 (ExecFloat.Binary.fma (-(sh / ch)) ch sh) :=
    fma_fin fnq fch fsh (big (by rw [vnq]; exact bt0.trans (by norm_num)))
  have et := tq_rnd (-val (sh / ch) * val ch + val sh)
  rw [← vnq, ← fma_val ft, vnq] at et
  have bt := rb et bt0
  have bw0 : |val (ExecFloat.Binary.fma (-(sh / ch)) ch sh) + val sl| ≤ 2 ^ 69 := by
    have := abs_add_le (val (ExecFloat.Binary.fma (-(sh / ch)) ch sh)) (val sl); linarith only [bsl, bt, this]
  have fw : Fin64 (ExecFloat.Binary.fma (-(sh / ch)) ch sh + sl) := add_fin ft fsl (big (bw0.trans (by norm_num)))
  have ew := tq_rnd (val (ExecFloat.Binary.fma (-(sh / ch)) ch sh) + val sl)
  rw [← add_val fw] at ew
  have bw := rb ew bw0
  set w := ExecFloat.Binary.fma (-(sh / ch)) ch sh + sl with hw
  have bt20 : |val w - val (sh / ch) * val cl| ≤ 2 ^ 72 := by
    have := abs_sub (val w) (val (sh / ch) * val cl)
    rw [abs_mul] at this
    have := mul_le_mul bq bcl (abs_nonneg _) (by positivity)
    linarith
  have ft2 : Fin64 (ExecFloat.Binary.fma (-(sh / ch)) cl w) :=
    fma_fin fnq fcl fw (big (by rw [vnq, show -val (sh / ch) * val cl + val w = val w - val (sh / ch) * val cl by ring]; exact bt20.trans (by norm_num)))
  have et2 := tq_rnd (val w - val (sh / ch) * val cl)
  rw [show val w - val (sh / ch) * val cl = val (-(sh / ch)) * val cl + val w by rw [vnq]; ring, ← fma_val ft2, vnq,
    show -val (sh / ch) * val cl + val w = val w - val (sh / ch) * val cl by ring] at et2
  have bt2 := rb et2 bt20
  have bd0 : |val ch + val cl| ≤ 3 := by
    have := abs_add_le (val ch) (val cl); linarith only [bcl, bch, this]
  have fd : Fin64 (ch + cl) := add_fin fch fcl (big (bd0.trans (by norm_num)))
  have ed := tq_rnd (val ch + val cl)
  rw [← add_val fd] at ed
  have bd1 : 1 / 2 ^ 63 ≤ |val (ch + cl)| := by
    have := abs_sub_abs_le_abs_sub (val ch + val cl) (val (ch + cl))
    rw [abs_sub_comm] at this
    linarith only [bCv, ed, this]
  have hd0 : val (ch + cl) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) bd1)
  set t2 := ExecFloat.Binary.fma (-(sh / ch)) cl w with ht2d
  have bql0 : |val t2 / val (ch + cl)| ≤ 2 ^ 140 := by
    rw [abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) bd1)]
    calc |val t2| ≤ 2 * 2 ^ 72 + 1 := bt2
      _ ≤ 2 ^ 140 * (1 / 2 ^ 63) := by norm_num
      _ ≤ 2 ^ 140 * |val (ch + cl)| := by gcongr
  have fql : Fin64 (t2 / (ch + cl)) := div_fin ft2 fd hd0 (big (bql0.trans (by norm_num)))
  have eql := tq_rnd (val t2 / val (ch + cl))
  rw [← div_val fd fql] at eql
  exact ⟨fq, fql, tq0_real hSlo hClo hC1 hs hsl hc hcl eq et ew et2 ed eql⟩

end Mathri.Tan
