/-
`mathri_erff_pN` in round-to-nearest (`Mathri.Erf.pnF`): `ErfSpec32 _ p` from the checks of
`Mathri.Erf.PnOK` (the cells of `Mathri.Erf.F32.PnCell`) with no axiom.

On `0 < a < 0x1.f64p1` the kernel is within `ρ·erf a + η` (`pnKer_spec`), at most `2^p` ulp when
`2^24·ρ + 1/2 ≤ 2^p`; from `0x1.f64p1` on the result is `±1`, within `2^-25` of `erf x`
(`Mathri.Erf.erf_big32`).
-/
module

public import Mathri.Erf.F32.PnIdx
public import Mathri.Erf.F32.PnCell
public import Mathri.Erf.Spec
import Mathri.Erf.F32.Range
import Mathri.Erf.F32.CR.Spec
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Ops
import Mathri.F32.Class
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats FloatLib.Numerics
open Mathri.F32 (inf32 ninf32)

/-- The cell `j` of the words `W` with the parameters of its check `P[j] = (s, M, n, m)`. -/
def pnCell (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) : PCell :=
  let q := P.getD j (0, 0, 0, 0)
  ⟨pnCoefs W (BitVec.ofNat 32 j), q.1, q.2.1, q.2.2.1, q.2.2.2⟩

/-- The checks of the cell `j`: its center is `j/8`, and `PCell.ok` within `ρ`. -/
def pnCellOK (fm : Bool) (ρ : ℚ) (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) : Bool :=
  F32.decodes (pnTab W.C (BitVec.ofNat 32 j)) ((j : ℚ) / 8) && (pnCell W P j).ok fm ρ j

/-- **The checks of an instance**: every cell (`pnCellOK`), `0 ≤ ρ` and `2^24·ρ + 1/2 ≤ 2^p`. -/
def PnOK (fm : Bool) (ρ : ℚ) (p : ℕ) (W : PnWords) (P : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range 32).all (pnCellOK fm ρ W P) &&
  decide (0 ≤ ρ) && decide (ρ * 2 ^ 24 + 1 / 2 ≤ 2 ^ p)

/-- `±0` give `±0`. -/
def PnZero (fm : Bool) (W : PnWords) : Prop :=
  pnF fm W (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    pnF fm W (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

private theorem lt_four {a : Binary32} (ha : Fin32 a) (hlt : ExecFloat.Binary.toNatBits a < wBig)
    (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31) : val a < 4 := by
  have hc := word_cmp32 ha (c := wBig) (by unfold wBig; norm_num)
  have hv : wordAbs32 wBig = 2009 / 512 := by unfold wordAbs32 wBig; norm_num
  rw [hv] at hc
  have := hc.1 (by rw [Nat.mod_eq_of_lt hw]; exact hlt)
  have h1 := (val_word_sign a ha).1 hw
  rw [abs_of_nonneg h1] at this
  linarith only [this]

/-- **The kernel** on `0 < a < 0x1.f64p1`. -/
theorem pnKer_spec {fm : Bool} {ρ : ℚ} {p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ p W P = true) {a : Binary32} (ha : Fin32 a) (ax : BitVec 32)
    (hax : ax.toNat = ExecFloat.Binary.toNatBits a)
    (hlt : ExecFloat.Binary.toNatBits a < wBig) (ha0 : 0 < val a) :
    Fin32 (pnKer fm W ax) ∧
      |val (pnKer fm W ax) - erf (val a)| ≤ ρ * erf (val a) + η := by
  have hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31 := by unfold wBig at hlt; omega
  obtain ⟨hj32, hjr, hjg⟩ := pnIdx_spec ha ax hax hlt
  have h4 := lt_four ha hlt hw31
  set jn := (pnIdx ax).toNat with hjn
  have hjv : pnIdx ax = BitVec.ofNat 32 jn := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold PnOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hcells, -⟩, -⟩ := hok
  have hc := hcells jn hj32
  unfold pnCellOK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hdec, hcell⟩ := hc
  obtain ⟨hcf, hcv⟩ := of_decodes hdec
  have hker : pnKer fm W ax = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a) *
      hornerW fm (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a) -
        ExecFloat.Binary.ofNatBits (pnTab W.C (BitVec.ofNat 32 jn)))
        (pnCoefs W (BitVec.ofNat 32 jn)) := by
    unfold pnKer; rw [hjv, hax]
  rw [hker, ExecFloat.Binary.ofNatBits_toNatBits]
  set cj : Binary32 := ExecFloat.Binary.ofNatBits (pnTab W.C (BitVec.ofNat 32 jn)) with hcj
  have hdiff : |val a - val cj| ≤ 1 / 16 := by rw [hcv]; push_cast; exact hjr
  have hsf : Fin32 (a - cj) := sub_fin ha hcf (by
    have : (1 : ℝ) / 16 ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num
    linarith only [hdiff, this])
  have hg : OnGrid (val a - val cj) := by rw [hcv]; push_cast; exact hjg
  have hsv := sub_exact hsf hg
  refine PCell.spec (e := pnCell W P jn) hcell ha hsf ha0 h4.le ?_ ?_
  · rw [hsv, hcv]; push_cast; ring
  · rw [hsv]; exact hdiff

/-- `ulp` is even. -/
private theorem ulp32_neg (v : ℝ) : ulp (-v) = ulp v := by
  unfold F32.ulp Formats.BinaryInterchange.Model.ulpAt
  rw [← Formats.Flocq.ulp_abs, abs_neg, Formats.Flocq.ulp_abs]

/-- From `ρ·erf a + η` to `2^p` ulp. -/
private theorem to_ulp {ρ : ℚ} {p : ℕ} (h : ρ * 2 ^ 24 + 1 / 2 ≤ 2 ^ p) {E d : ℝ} (hE : 0 < E)
    (hρ : 0 ≤ (ρ : ℝ)) (hd : d ≤ ρ * E + η) : d ≤ 2 ^ (p : ℤ) * ulp E := by
  have h' : (ρ : ℝ) * 2 ^ 24 + 1 / 2 ≤ 2 ^ p := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this; exact this
  obtain ⟨c, hc, hu, -, -⟩ := ulp_spec E
  have u1 := ulp_ge E
  rw [abs_of_pos hE, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at u1
  have u2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp E := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  have hη : (2 : ℝ) ^ (-149 : ℤ) = 2 * η := by rw [η_eq]; norm_num
  have hup : (0 : ℝ) ≤ ulp E := by linarith only [u2, hη, show (0 : ℝ) ≤ η by rw [η_eq]; norm_num]
  have e1 : E ≤ 2 ^ 24 * ulp E := by
    have := mul_le_mul_of_nonneg_left u1 (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
    linarith only [this]
  have e2 : (ρ : ℝ) * E ≤ ρ * (2 ^ 24 * ulp E) := mul_le_mul_of_nonneg_left e1 hρ
  have e3 : ((ρ : ℝ) * 2 ^ 24 + 1 / 2) * ulp E ≤ 2 ^ p * ulp E :=
    mul_le_mul_of_nonneg_right h' hup
  rw [zpow_natCast]
  nlinarith only [hd, e2, e3, u2, hη]

/-- The zeros of a finite binary32. -/
private theorem zero_cases' {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
  have hw := word_zero hx h0
  have hb := bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]

/-- The kernel on the magnitude of a finite nonzero `x` below `0x1.f64p1`. -/
private theorem pn_core {fm : Bool} {ρ : ℚ} {p : ℕ} {W : PnWords}
    {P : List (ℕ × ℕ × ℕ × ℕ)} (hok : PnOK fm ρ p W P = true) {x : Binary32} (hx : Fin32 x)
    (h0 : val x ≠ 0) (hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig) :
    Fin32 (pnKer fm W (wordOf x &&& 0x7fffffff#32)) ∧
      |val (pnKer fm W (wordOf x &&& 0x7fffffff#32)) - erf (|val x|)| ≤
        2 ^ (p : ℤ) * ulp (erf (|val x|)) := by
  have hρ : 0 ≤ ρ ∧ ρ * 2 ^ 24 + 1 / 2 ≤ 2 ^ p := by
    unfold PnOK at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.2, hok.2⟩
  have hxa := abs_fin hx
  have hv := val_abs hx
  have hpos : 0 < val (ExecFloat.Binary.abs x) := by rw [hv]; exact abs_pos.2 h0
  have hbits := toNatBits_abs x
  rw [ax_toNat] at hbits
  obtain ⟨hf, hd⟩ := pnKer_spec hok hxa (wordOf x &&& 0x7fffffff#32)
    (by rw [toNatBits_abs32, ax_toNat]) (by rw [toNatBits_abs32]; exact hb) hpos
  rw [hv] at hd
  refine ⟨hf, to_ulp hρ.2 (erf_pos (abs_pos.2 h0)) (by exact_mod_cast hρ.1) hd⟩

/-- **Every finite input.** -/
theorem pnF_close {fm : Bool} {ρ : ℚ} {p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ p W P = true) (hz : PnZero fm W) {x : Binary32} (hx : Fin32 x) :
    Fin32 (pnF fm W x) ∧ |val (pnF fm W x) - erf (val x)| ≤ 2 ^ (p : ℤ) * ulp (erf (val x)) := by
  have hp1 : (1 : ℝ) ≤ 2 ^ (p : ℤ) := by
    rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  by_cases h0 : val x = 0
  · rcases zero_cases' hx h0 with rfl | rfl
    · rw [hz.1, h0]
      refine ⟨hx, ?_⟩
      rw [erf_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))
    · rw [hz.2, h0]
      refine ⟨hx, ?_⟩
      rw [erf_zero, sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp_ge _))
  have hw := bits32_lt x
  unfold pnF erfTopF
  dsimp only
  rw [word_abs_toNat _ hw, ite_eq_left (by have := fin_ax hx; rwa [ax_toNat] at this)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig % 2 ^ 32
  · rw [ite_eq_left hb]
    have hb' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig := by
      have : wBig % 2 ^ 32 = wBig := Nat.mod_eq_of_lt (by unfold wBig; norm_num)
      omega
    obtain ⟨kf, kb⟩ := pn_core hok hx h0 hb'
    have hxs := val_word_sign x hx
    unfold pnSgn
    have hux : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat =
        ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    have hker : wordOf x &&& 0x7fffffff#32 =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 := rfl
    rw [← hker] at *
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [hux, ite_eq_left (by omega)] 
      have hxp : 0 ≤ val x := hxs.1 (by omega)
      rw [abs_of_nonneg hxp] at kb
      exact ⟨kf, kb⟩
    · rw [hux, ite_eq_right (by omega)]
      have hxn : val x ≤ 0 := hxs.2.1 (by omega)
      rw [abs_of_nonpos hxn] at kb
      refine ⟨neg_fin kf, ?_⟩
      have e : erf (val x) = -erf (-val x) := by rw [← erf_neg, neg_neg]
      rw [val_neg kf, e, ulp32_neg,
        show -val (pnKer fm W (wordOf x &&& 0x7fffffff#32)) - -erf (-val x) =
          -(val (pnKer fm W (wordOf x &&& 0x7fffffff#32)) - erf (-val x)) by ring, abs_neg]
      exact kb
  · rw [ite_eq_right hb, show (0x80000000#32).toNat = 0x80000000 from rfl]
    have hbig : 2009 / 512 ≤ |val x| := by
      have hc := word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
      have hv : wordAbs32 wBig = 2009 / 512 := by unfold wordAbs32 wBig; norm_num
      rw [hv] at hc
      have hb2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig := by
        intro h
        exact hb (by have : wBig % 2 ^ 32 = wBig := Nat.mod_eq_of_lt (by unfold wBig; norm_num)
                     omega)
      rcases Nat.lt_or_ge wBig (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨b1, b2⟩ := erf_big32 hbig
    have hu : (1 : ℝ) / 2 ^ 25 ≤ ulp (erf (val x)) := by
      have := ulp_ge (erf (val x))
      have e : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [e] at this
      have : (1 : ℝ) / 2 ^ 24 * (1 - 1 / 2 ^ 25) ≤ 1 / 2 ^ 24 * |erf (val x)| := by
        rw [← erf_abs]; exact mul_le_mul_of_nonneg_left b1.le (by norm_num)
      have : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 ^ 24 * (1 - 1 / 2 ^ 25) := by norm_num
      linarith
    have hu1 : ulp (erf (val x)) ≤ 2 ^ (p : ℤ) * ulp (erf (val x)) :=
      le_mul_of_one_le_left (by linarith only [hu, show (0 : ℝ) < 1 / 2 ^ 25 by positivity]) hp1
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ite_eq_left (by omega)]
      obtain ⟨o1, ov⟩ := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [show (0x3f800000#32).toNat = 0x3f800000 from rfl]
      refine ⟨o1, ?_⟩
      rw [ov]
      have hxp : 0 < val x := by
        rcases ((val_word_sign x hx).1 hs).eq_or_lt with h' | h'
        · exact absurd h'.symm h0
        · exact h'
      rw [abs_of_pos hxp] at b1 b2
      rw [abs_of_pos (by push_cast; linarith)]; push_cast; linarith
    · rw [ite_eq_right (by omega)]
      obtain ⟨o1, ov⟩ := of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      rw [show (0xbf800000#32).toNat = 0xbf800000 from rfl]
      refine ⟨o1, ?_⟩
      rw [ov]
      have hxn : val x < 0 := lt_of_le_of_ne ((val_word_sign x hx).2.1 (by omega)) h0
      rw [abs_of_neg hxn] at b1 b2
      rw [erf_neg] at b1 b2
      rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith

/-- The non-finite inputs: NaN to NaN, `+∞` to `1`, `-∞` to `-1`. -/
theorem erfTopF_special (S : BitVec 32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfTopF S x) = true) ∧
    erfTopF S inf32 = one32 ∧ erfTopF S ninf32 = mone32 := by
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
    unfold erfTopF
    dsimp only
    rw [word_abs_toNat _ (bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfTopF inf32 one32; simp +decide only [ite_true, ite_false]
  · unfold erfTopF ninf32 mone32; simp +decide only [ite_true, ite_false]

/-- **`mathri_erff_pN` in round-to-nearest.** -/
theorem pnF_spec {fm : Bool} {ρ : ℚ} {p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ p W P = true) (hz : PnZero fm W) : ErfSpec32 (pnF fm W) p := by
  obtain ⟨s1, s2, s3⟩ := erfTopF_special (pnSgn fm W)
  refine ⟨fun x hx => pnF_close hok hz hx, s1, s2, s3, fun x hx h0 => ?_⟩
  rcases zero_cases' hx h0 with rfl | rfl
  · exact hz.1
  · exact hz.2

/-- The program. -/
theorem pnFn_spec {fm : Bool} {ρ : ℚ} {p : ℕ} {W : PnWords} {P : List (ℕ × ℕ × ℕ × ℕ)}
    (hok : PnOK fm ρ p W P = true) (hz : PnZero fm W) (name : String) :
    ErfSpec32 (pnFn fm W name).run p := by
  have : (pnFn fm W name).run = pnF fm W := funext (pnFn_run fm W name)
  rw [this]; exact pnF_spec hok hz

end Mathri.Erf
