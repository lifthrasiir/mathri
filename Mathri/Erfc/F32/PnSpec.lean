/-
`mathri_erfcf_pN` in round-to-nearest (`Mathri.Erfc.pnF`): `ErfcSpec32 _ p` from the checks of
`Mathri.Erfc.PnOK` (the cells of `Mathri.Erfc.PnCell`) with no axiom.

On `x < 161/16` and `-0x1.f64p1 < x` the kernel is within `ρ·erfc x + t·η` (`pnKerC_spec`), at most
`2^p` ulp when `2^24·ρ + t/2 ≤ 2^p`; from `161/16` on the result is `0`, below `2^-150` of `erfc x`
(`Mathri.Erfc.erfc_tiny32`), and up to `-0x1.f64p1` it is `2`, within `2^-25` of `erfc x`
(`Mathri.Erf.erf_big32`).
-/
module

public import Mathri.Erfc.F32.PnIdx
public import Mathri.Erfc.F32.PnCell
public import Mathri.Erfc.Spec
public import Mathri.F32.Word
import Mathri.Erfc.F32.Range
import Mathri.Erf.F32.Range
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Ops
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Erfc

open Mathri.F32 FloatLib.Floats FloatLib.Numerics Mathri.Erf
open Mathri.F32 (inf32 ninf32)

/-- The cell `k` of the words `W` with the parameters of its check `P[k] = (s, M, n, m)`. -/
def pnCell (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) : PCell :=
  let q := P.getD k (0, 0, 0, 0)
  ⟨pnCoefs W (BitVec.ofNat 32 k), q.1, q.2.1, q.2.2.1, q.2.2.2⟩

/-- The checks of the cell `k`: its center is `cellCenter k`, and `PCell.ok` within `ρ`, `t·η`. -/
def pnCellOK (fm : Bool) (ρ : ℚ) (t : ℕ) (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) :
    Bool :=
  F32.decodes (pnTab W.C (BitVec.ofNat 32 k)) (cellCenter k) &&
    (pnCell W P k).ok fm ρ t (cellCenter k)

/-- **The checks of an instance**: every cell (`pnCellOK`), `0 ≤ ρ` and `2^24·ρ + t/2 ≤ 2^p`. -/
def PnOK (fm : Bool) (ρ : ℚ) (t p : ℕ) (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range nCell).all (pnCellOK fm ρ t W P) &&
  decide (0 ≤ ρ) && decide (ρ * 2 ^ 24 + t / 2 ≤ 2 ^ p)

/-- `±0` give `1`. -/
def PnZero (fm : Bool) (W : PnWords) : Prop :=
  pnF fm W (ExecFloat.Binary.ofNatBits 0) = one32 ∧
    pnF fm W (ExecFloat.Binary.ofNatBits 0x80000000) = one32

/-- **The kernel** on a finite `x` in the range of the cells. -/
theorem pnKerC_spec {fm : Bool} {ρ : ℚ} {t p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ t p W P = true) {x : Binary32} (hx : Fin32 x)
    (hin : (ExecFloat.Binary.toNatBits x < wHi) ∨
      (0x80000000 ≤ ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig)) :
    Fin32 (pnKerC fm W (wordOf x)) ∧
      |val (pnKerC fm W (wordOf x)) - erfc (val x)| ≤ ρ * erfc (val x) + t * η := by
  obtain ⟨hk, hr, hg⟩ := pnIdxC_spec hx (wordOf x) (wordOf_toNat x) hin
  set k := (pnIdxC (wordOf x)).toNat with hkd
  have hkv : pnIdxC (wordOf x) = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nCell at hk; omega)]
  unfold PnOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨⟨hcells, hρ⟩, -⟩ := hok
  have hc := hcells k hk
  unfold pnCellOK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hdec, hcell⟩ := hc
  obtain ⟨hcf, hcv⟩ := of_decodes hdec
  set cj : Binary32 := ExecFloat.Binary.ofNatBits (pnTab W.C (BitVec.ofNat 32 k)) with hcj
  have hker : pnKerC fm W (wordOf x) = hornerW fm (x - cj) (pnCoefs W (BitVec.ofNat 32 k)) := by
    unfold pnKerC
    rw [hkv, wordOf_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hker]
  have hdiff : |val x - val cj| ≤ 1 / 32 := by rw [hcv]; exact hr
  have hsf : Fin32 (x - cj) := sub_fin hx hcf (by
    have : (1 : ℝ) / 32 ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num
    linarith only [hdiff, this])
  have hg' : OnGrid (val x - val cj) := by rw [hcv]; exact hg
  have hsv := sub_exact hsf hg'
  have hρ' : (0 : ℚ) ≤ ρ := hρ
  obtain ⟨hf, hb⟩ := PCell.spec (e := pnCell W P k) hρ' hcell hsf (by rw [hsv]; exact hdiff)
  refine ⟨hf, ?_⟩
  have hxe : (cellCenter k : ℝ) + val (x - cj) = val x := by
    rw [hsv, hcv]; ring
  rw [hxe] at hb
  exact hb

/-- `ulp` of a positive real is at least `2^-149`. -/
private theorem two_pow_le_ulp (E : ℝ) : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp E := by
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec E
  rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc

/-- From `ρ·erfc x + t·η` to `2^p` ulp. -/
private theorem to_ulp {ρ : ℚ} {t p : ℕ} (h : ρ * 2 ^ 24 + t / 2 ≤ 2 ^ p) {E d : ℝ}
    (hE : 0 < E) (hρ : 0 ≤ (ρ : ℝ)) (hd : d ≤ ρ * E + t * η) : d ≤ 2 ^ (p : ℤ) * ulp E := by
  have h' : (ρ : ℝ) * 2 ^ 24 + t / 2 ≤ 2 ^ p := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this; exact this
  have u1 := ulp_ge E
  rw [abs_of_pos hE, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
  have u2 := two_pow_le_ulp E
  have hη : (2 : ℝ) ^ (-149 : ℤ) = 2 * η := by rw [η_eq]; norm_num
  have hup : (0 : ℝ) ≤ ulp E := by linarith only [u2, hη, show (0 : ℝ) ≤ η by rw [η_eq]; norm_num]
  have e1 : E ≤ 2 ^ 24 * ulp E := by
    have := mul_le_mul_of_nonneg_left u1 (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
    linarith only [this]
  have e2 : (ρ : ℝ) * E ≤ ρ * (2 ^ 24 * ulp E) := mul_le_mul_of_nonneg_left e1 hρ
  have e3 : ((ρ : ℝ) * 2 ^ 24 + t / 2) * ulp E ≤ 2 ^ p * ulp E :=
    mul_le_mul_of_nonneg_right h' hup
  have e4 : (t : ℝ) * η = t / 2 * (2 * η) := by ring
  have e5 : (t : ℝ) / 2 * (2 * η) ≤ t / 2 * ulp E :=
    mul_le_mul_of_nonneg_left (by linarith only [u2, hη]) (by positivity)
  rw [zpow_natCast]
  calc d ≤ ρ * E + t * η := hd
    _ ≤ ρ * (2 ^ 24 * ulp E) + t / 2 * ulp E := by linarith only [e2, e4, e5]
    _ = (ρ * 2 ^ 24 + t / 2) * ulp E := by ring
    _ ≤ 2 ^ p * ulp E := e3

/-- The zeros of a finite binary32. -/
private theorem zero_cases' {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := word_zero hx h0
  have hb := bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- `erfc` of `x ≥ 161/16` is below `2^-150`: `0` is within `2^p` ulp. -/
private theorem close_zero {p : ℕ} {x : ℝ} (hx : 161 / 16 ≤ x) :
    |(0 : ℝ) - erfc x| ≤ 2 ^ (p : ℤ) * ulp (erfc x) := by
  obtain ⟨h1, h2⟩ := erfc_tiny32 hx
  have u2 := two_pow_le_ulp (erfc x)
  have hp1 : (1 : ℝ) ≤ 2 ^ (p : ℤ) := by rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  have hu : (0 : ℝ) ≤ ulp (erfc x) := le_trans (by positivity) u2
  rw [zero_sub, abs_neg, abs_of_pos h1]
  have h3 : (1 : ℝ) / 2 ^ 150 ≤ ulp (erfc x) :=
    le_trans (by norm_num : (1 : ℝ) / 2 ^ 150 ≤ 2 ^ (-149 : ℤ)) u2
  calc erfc x ≤ ulp (erfc x) := (h2.trans_le h3).le
    _ ≤ 2 ^ (p : ℤ) * ulp (erfc x) := le_mul_of_one_le_left hu hp1

/-- `erfc` of `x ≤ -2009/512` is within `2^-25` of `2`: `2` is within `2^p` ulp. -/
private theorem close_two {p : ℕ} {x : ℝ} (hx : x ≤ -(2009 / 512)) :
    |(2 : ℝ) - erfc x| ≤ 2 ^ (p : ℤ) * ulp (erfc x) := by
  obtain ⟨b1, b2⟩ := erf_big32 (x := -x) (by linarith only [hx])
  rw [erf_neg] at b1 b2
  have hE : 1 ≤ erfc x := by unfold erfc; linarith only [b1]
  have hE2 := erfc_lt_two x
  have u1 := ulp_ge (erfc x)
  rw [abs_of_pos (by linarith only [hE]), show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
  have hp1 : (1 : ℝ) ≤ 2 ^ (p : ℤ) := by rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  have hu : (1 : ℝ) / 2 ^ 25 ≤ ulp (erfc x) := by
    have : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 ^ 24 * erfc x := by
      have : (1 : ℝ) / 2 ^ 24 * 1 ≤ 1 / 2 ^ 24 * erfc x :=
        mul_le_mul_of_nonneg_left hE (by norm_num)
      have : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 ^ 24 * 1 := by norm_num
      linarith only [this, ‹(1 : ℝ) / 2 ^ 24 * 1 ≤ 1 / 2 ^ 24 * erfc x›]
    linarith only [this, u1]
  have hd : |(2 : ℝ) - erfc x| ≤ 1 / 2 ^ 25 := by
    rw [abs_of_nonneg (by linarith only [hE2])]
    unfold erfc; linarith only [b1]
  have hup : (0 : ℝ) ≤ ulp (erfc x) := le_trans (by positivity) hu
  exact hd.trans (hu.trans (le_mul_of_one_le_left hup hp1))

/-- **Every finite input.** -/
theorem pnF_close {fm : Bool} {ρ : ℚ} {t p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ t p W P = true) {x : Binary32} (hx : Fin32 x) :
    Fin32 (pnF fm W x) ∧ |val (pnF fm W x) - erfc (val x)| ≤ 2 ^ (p : ℤ) * ulp (erfc (val x)) := by
  have hw := bits32_lt x
  have hρ : 0 ≤ ρ ∧ ρ * 2 ^ 24 + t / 2 ≤ 2 ^ p := by
    unfold PnOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, hok.2⟩
  have hρr : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ.1
  have hEp := erfc_pos (val x)
  have hwhi : (BitVec.ofNat 32 wHi).toNat = wHi := by
    rw [BitVec.toNat_ofNat]; unfold wHi; norm_num
  have hwbig : (BitVec.ofNat 32 wBig).toNat = wBig := by
    rw [BitVec.toNat_ofNat]; unfold wBig; norm_num
  have hux : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  unfold pnF erfcTopF
  dsimp only
  rw [word_abs_toNat _ hw, ite_eq_left (by have := fin_ax hx; rwa [ax_toNat] at this)]
  rw [hux, hwhi, hwbig, show (0x80000000#32).toNat = 0x80000000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
  · -- x ≥ 0
    rw [ite_eq_left hs]
    by_cases hb : ExecFloat.Binary.toNatBits x < wHi
    · rw [decide_eq_true hb, ite_eq_left rfl]
      obtain ⟨kf, kb⟩ := pnKerC_spec hok hx (Or.inl hb)
      refine ⟨kf, ?_⟩
      exact to_ulp hρ.2 hEp hρr kb
    · rw [decide_eq_false hb, ite_eq_right (by simp), ite_eq_left hs]
      obtain ⟨o1, ov⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      have hc := word_cmp32 hx (c := wHi) (by unfold wHi; norm_num)
      have hv : wordAbs32 wHi = 161 / 16 := by unfold wordAbs32 wHi; norm_num
      rw [hv] at hc
      have hxp := (val_word_sign x hx).1 hs
      have hge : 161 / 16 ≤ |val x| := by
        rcases Nat.lt_or_ge wHi (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
        · exact (hc.2.2 h').le
        · exact (hc.2.1 (by rw [Nat.mod_eq_of_lt (by omega)] at *; omega)).ge
      rw [abs_of_nonneg hxp] at hge
      refine ⟨o1, ?_⟩
      rw [ov]
      push_cast
      exact close_zero hge
  · -- x < 0
    rw [ite_eq_right hs]
    by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig
    · rw [decide_eq_true hb, ite_eq_left rfl]
      obtain ⟨kf, kb⟩ := pnKerC_spec hok hx (Or.inr ⟨by omega, hb⟩)
      exact ⟨kf, to_ulp hρ.2 hEp hρr kb⟩
    · rw [decide_eq_false hb, ite_eq_right (by simp), ite_eq_right hs]
      obtain ⟨o1, ov⟩ := of_decodes (w := 0x40000000) (q := 2) (by decide +kernel)
      have hc := word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
      have hv : wordAbs32 wBig = 2009 / 512 := by unfold wordAbs32 wBig; norm_num
      rw [hv] at hc
      have hxn := (val_word_sign x hx).2.1 (by omega)
      have hge : 2009 / 512 ≤ |val x| := by
        rcases Nat.lt_or_ge wBig (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
        · exact (hc.2.2 h').le
        · exact (hc.2.1 (by omega)).ge
      rw [abs_of_nonpos hxn] at hge
      refine ⟨by simpa [show (0x40000000#32).toNat = 0x40000000 from rfl] using o1, ?_⟩
      rw [show (0x40000000#32).toNat = 0x40000000 from rfl, ov]
      push_cast
      exact close_two (by linarith only [hge])

/-- The non-finite inputs: NaN to NaN, `+∞` to `+0`, `-∞` to `2`. -/
theorem erfcTopF_special (S : BitVec 32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfcTopF S x) = true) ∧
    erfcTopF S inf32 = pzero32 ∧ erfcTopF S ninf32 = two32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold erfcTopF
    dsimp only
    rw [word_abs_toNat _ (bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfcTopF inf32 pzero32; simp +decide only [ite_true, ite_false]
  · unfold erfcTopF ninf32 two32; simp +decide only [ite_true, ite_false]

/-- **`mathri_erfcf_pN` in round-to-nearest.** -/
theorem pnF_spec {fm : Bool} {ρ : ℚ} {t p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ t p W P = true) (hz : PnZero fm W) : ErfcSpec32 (pnF fm W) p := by
  obtain ⟨s1, s2, s3⟩ := erfcTopF_special (pnKerC fm W)
  refine ⟨fun x hx => pnF_close hok hx, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases' hx h0 with rfl | rfl
  · exact hz.1
  · exact hz.2

/-- The program. -/
theorem pnFn_spec {fm : Bool} {ρ : ℚ} {t p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ t p W P = true) (hz : PnZero fm W) (name : String) :
    ErfcSpec32 (pnFn fm W name).run p := by
  have : (pnFn fm W name).run = pnF fm W := funext (pnFn_run fm W name)
  rw [this]; exact pnF_spec hok hz

end Mathri.Erfc
