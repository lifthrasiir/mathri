/-
The evaluation of a zero cell of the binary64 `lgamma` (`Mathri.Lgamma.ZCert`), round-to-nearest,
and its bound: within `2^-54·|log |Γ(x)||` of `log |Γ(x)|`, hence faithful (`zEv_spec`).

With `h = x - c` (`c = ch + cl`) split exactly into `hs + h2`, `u = S·hs` and `σ = S·h2`, the
polynomial is `P(u) = u·A(u)`: `A(u) = a1 + u·(q₀ + u·Q(u))` as a double-double from
`Mathri.F64.hddM` (a `Mathri.Tgamma.DCell` with `c0 = a1`, `c1 = q₀`), normalized to `Ah + Al`; then
`u·Ah` exactly as `p + e` (`Mathri.Tgamma.tg_tp`) and

    y = p + ((e + u·Al) + (σ·Ah + kw)),

`kw ≈ log |Γ(c)|`. The certificate (`ZCert.cok`) bounds the Taylor model and `|log |Γ(c)||`; the
check `ZCert.wok` bounds the roundings against `2^-54` of the lower bound `(M - E1)·|h| - Kb` of
`|log |Γ(x)||`.
-/
module

public import Mathri.Lgamma.F64.ZCert
public import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.Pow.F64.P0.LnOps

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 Mathri.Tgamma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW tailM decodes_dq forall₂_dq)
open Mathri.Pow (pdTP)
open Mathri.Pow.F64.Ln (sterbenz_abs)

set_option exponentiation.threshold 2000

/-! ## The words and the check -/

namespace ZCert

/-- The word of `S = 2^s`. -/
def Sw (z : ZCert) : ℕ := (1023 + z.s) * 2 ^ 52
/-- The double-double head of `A`: `c0 = a1h + a1l`, `c1 = q₀ = wh + wl` (`wh` of 26 bits), on
`|u| ≤ Ru`. -/
def dc (z : ZCert) (wh wl : ℕ) : DCell :=
  ⟨[z.ws.getD 0 0, z.ws.getD 1 0, wh, wl] ++ z.ws.drop 3, z.S * (1 + 1 / 2 ^ 52) * z.R⟩
def Ku (z : ZCert) : ℚ := z.S * (1 + 1 / 2 ^ 52)
def Ru (z : ZCert) : ℚ := z.Ku * z.R
/-- The bound on `|A|` and on `|Ah|`. -/
def AB (z : ZCert) (wh wl : ℕ) : ℚ := pabs (z.dc wh wl).P z.Ru
def AhB (z : ZCert) (wh wl : ℕ) : ℚ := 2 * (z.AB wh wl + (z.dc wh wl).E)
/-- The lower bound of `|A|`. -/
def Alo (z : ZCert) (wh wl : ℕ) : ℚ :=
  |dq (z.ws.getD 0 0)| - |dq (z.ws.getD 1 0)| - z.Ru * pabs ((z.dc wh wl).P.drop 1) z.Ru
/-- The least `|h|`: `dm`, or `2^(e-53)` when `cl = 0`. -/
def dmin (z : ZCert) : ℚ := if dq z.cl = 0 then 2 ^ z.e.toNat / 2 ^ 53 else z.dm
/-- The coefficients of the bound `C1·|h| + C0`. -/
def C1 (z : ZCert) (wh wl : ℕ) : ℚ :=
  z.Ku * (z.dc wh wl).E + z.Ku / 2 ^ 52 * ((z.dc wh wl).E + z.Ru * plip (z.dc wh wl).P z.Ru) +
    z.e1b + z.Ku * z.AhB wh wl / 2 ^ 100
def C0 (z : ZCert) : ℚ := 7 / 2 ^ 1000 + 3 / 2 ^ 53 * (z.kbb + z.ekb) + z.ekb

/-- The check of the evaluation. -/
def wok (z : ZCert) (wh wl : ℕ) : Bool :=
  (z.dc wh wl).ok && decide (dq wh + dq wl = dq (z.ws.getD 2 0)) && decide (2 < z.ws.length) &&
    decodes z.Sw z.S && isFinW z.kw && isFinW z.rw && decide (dq z.rw + |dq z.cl| ≤ z.R) &&
    decide (0 ≤ z.e) && decide (z.e ≤ 10) && decide (1 / 2 ^ 300 ≤ z.dmin) &&
    decide (dq z.rw ≤ |dq z.ch| / 4) && decide (|dq z.ch| ≤ 32) &&
    decide (2 * (z.dc wh wl).L + (z.dc wh wl).E + 1 / 2 ^ 300 ≤ z.Alo wh wl) &&
    (if dq z.cl = 0 then decide (2 ^ z.e.toNat ≤ dq z.ch ∧ dq z.rw ≤ 2 ^ z.e.toNat / 2)
     else decide (2 ^ z.e.toNat ≤ |dq z.ch| - dq z.rw ∧ |dq z.cl| ≤ 2 ^ z.e.toNat / 2 ^ 53 ∧
       z.dm ≤ |dq z.cl| ∧ z.dm ≤ 2 ^ z.e.toNat / 2 ^ 52 - |dq z.cl|)) &&
    decide (z.C1 wh wl ≤ (z.M - z.e1b) / 2 ^ 54) &&
    decide (z.C0 + z.kbb / 2 ^ 54 ≤ z.dmin * ((z.M - z.e1b) / 2 ^ 54 - z.C1 wh wl)) &&
    decide (z.AhB wh wl ≤ 2 ^ 10) && decide (z.kbb + z.ekb ≤ 1)

theorem wok_parts {z : ZCert} {wh wl : ℕ} (hw : z.wok wh wl = true) :
    (z.dc wh wl).ok = true ∧ dq wh + dq wl = dq (z.ws.getD 2 0) ∧ 2 < z.ws.length ∧
      decodes z.Sw z.S = true ∧ isFinW z.kw = true ∧ isFinW z.rw = true ∧
      dq z.rw + |dq z.cl| ≤ z.R ∧ 0 ≤ z.e ∧ z.e ≤ 10 ∧ 1 / 2 ^ 300 ≤ z.dmin ∧
      dq z.rw ≤ |dq z.ch| / 4 ∧ |dq z.ch| ≤ 32 ∧
      2 * (z.dc wh wl).L + (z.dc wh wl).E + 1 / 2 ^ 300 ≤ z.Alo wh wl ∧
      (if dq z.cl = 0 then decide (2 ^ z.e.toNat ≤ dq z.ch ∧ dq z.rw ≤ 2 ^ z.e.toNat / 2)
       else decide (2 ^ z.e.toNat ≤ |dq z.ch| - dq z.rw ∧ |dq z.cl| ≤ 2 ^ z.e.toNat / 2 ^ 53 ∧
         z.dm ≤ |dq z.cl| ∧ z.dm ≤ 2 ^ z.e.toNat / 2 ^ 52 - |dq z.cl|)) = true ∧
      z.C1 wh wl ≤ (z.M - z.e1b) / 2 ^ 54 ∧
      z.C0 + z.kbb / 2 ^ 54 ≤ z.dmin * ((z.M - z.e1b) / 2 ^ 54 - z.C1 wh wl) ∧
      z.AhB wh wl ≤ 2 ^ 10 ∧ z.kbb + z.ekb ≤ 1 := by
  simp only [ZCert.wok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hw
  exact hw

end ZCert

/-! ## The program -/

/-- **A zero cell at `x`.** -/
noncomputable def zEv (nf : Bool) (ch cl S kw : Binary64) (e : DCell) (x : Binary64) : Binary64 :=
  let h1 := x - ch
  let hs := h1 - cl
  let h2 := (h1 - hs) - cl
  let u := hs * S
  let a := e.eval .nearest u
  let ah := a.1 + a.2
  let al := (a.1 - ah) + a.2
  let p := u * ah
  p + ((pdTP nf u ah p + u * al) + ((h2 * S) * ah + kw))

/-! ## Exact steps -/

private theorem qc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

/-- **Fast2Sum on a difference**: `(s - RN(s - t)) - t` is the error of `s - t`, for `|t| ≤ |s|`. -/
theorem f2s_sub {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t) (hsb : |val s| ≤ 2 ^ 60)
    (hts : |val t| ≤ |val s|) (hs0 : 1 / 2 ^ 1000 ≤ |val s|) :
    Fin64 (s - t) ∧ val (s - t) = Model.roundAt fmt (val s - val t) ∧
      Fin64 ((s - (s - t)) - t) ∧ val ((s - (s - t)) - t) = val s - val t - val (s - t) := by
  have hbig : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hst : |val s - val t| ≤ 2 ^ 61 := (abs_sub _ _).trans (by linarith only [hsb, hts])
  have fh : Fin64 (s - t) := sub_fin fs ft (hst.trans (by linarith only [hbig]))
  have vh := sub_val fh
  have herr := rerr (val s - val t)
  have hhb : |val (s - t)| ≤ 2 ^ 62 := by
    rw [vh]; have := abs_le_of_sub herr; linarith only [hst, this]
  have hg : OnGrid (val s - val (s - t)) := by
    rw [vh, sub_eq_add_neg (val s) (val t)]
    exact f2s_first_onGrid .nearest (onGrid_val fs) (onGrid_neg (onGrid_val ft)) (by rwa [abs_neg])
      (le_trans (by norm_num) hs0)
  have fd : Fin64 (s - (s - t)) := sub_fin fs fh (by
    have := abs_sub (val s) (val (s - t)); linarith only [this, hsb, hhb, hbig])
  have vd := sub_exact fd hg
  have fe : Fin64 ((s - (s - t)) - t) := sub_fin fd ft (by
    rw [vd]
    have h1 := abs_sub (val s - val (s - t)) (val t)
    have h2 := abs_sub (val s) (val (s - t))
    linarith only [h1, h2, hsb, hhb, hts, hbig])
  refine ⟨fh, vh, fe, ?_⟩
  rw [sub_exact fe (by
    rw [vd, vh, show val s - Model.roundAt fmt (val s - val t) - val t =
      val s + -val t - Model.roundAt fmt (val s + -val t) by rw [← sub_eq_add_neg]; ring]
    exact add_err_onGrid (onGrid_val fs) (onGrid_neg (onGrid_val ft))), vd]
  ring

/-- A product by `2^s` is exact (up to `2^1000`). -/
theorem mul_pow2 {a S : Binary64} (fa : Fin64 a) (fS : Fin64 S) {s : ℕ} (hS : val S = 2 ^ s)
    (hb : |val a| * 2 ^ s ≤ 2 ^ 1000) : Fin64 (a * S) ∧ val (a * S) = val a * 2 ^ s := by
  have hf : Fin64 (a * S) := mul_fin fa fS (by
    rw [hS, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
    exact hb.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [mul_exact hf, hS]
  rw [hS]
  obtain ⟨m, e, h, hm, he⟩ := onGrid_val fa
  refine ⟨m, e + s, ?_, hm, by omega⟩
  rw [h, zpow_add₀ (by norm_num), zpow_natCast]; ring

/-- Two grid points `≥ 2^E` apart from each other by `2^(E-52)` at least. -/
private theorem grid_sep {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) {E : ℤ}
    (ha' : (2 : ℝ) ^ E ≤ |a|) (hb' : (2 : ℝ) ^ E ≤ |b|) :
    ∃ k : ℤ, a - b = k * 2 ^ (E - 52) := by
  obtain ⟨n, hn⟩ := exists_int_of_le ha E ha'
  obtain ⟨m, hm⟩ := exists_int_of_le hb E hb'
  exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩

private theorem int_ne {k : ℤ} {U v : ℝ} (hU : 0 < U) (hv : v = k * U) (h : v ≠ 0) : U ≤ |v| := by
  have hk : k ≠ 0 := by rintro rfl; simp at hv; exact h hv
  rw [hv, abs_mul, abs_of_pos hU]
  have : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  nlinarith only [this, hU]

/-- **The split of `h = x - c`**: `hs + h2 = h`, `hs = RN(h)`, `|h| ≥ dmin`, `|h| ≤ R`. -/
theorem z_split (z : ZCert) {wh wl : ℕ} (hc : z.cok = true) (hw : z.wok wh wl = true) {x : Binary64}
    (fx : Fin64 x) (hin : |val x - dq z.ch| ≤ dq z.rw) (hne : dq z.cl = 0 → val x ≠ dq z.ch) :
    Fin64 ((x - f64w z.ch) - f64w z.cl) ∧
      val ((x - f64w z.ch) - f64w z.cl) = Model.roundAt fmt (val x - z.c) ∧
      Fin64 (((x - f64w z.ch) - ((x - f64w z.ch) - f64w z.cl)) - f64w z.cl) ∧
      val ((x - f64w z.ch) - f64w z.cl) +
          val (((x - f64w z.ch) - ((x - f64w z.ch) - f64w z.cl)) - f64w z.cl) = val x - z.c ∧
      (z.dmin : ℝ) ≤ |val x - z.c| ∧ |val x - z.c| ≤ z.R := by
  obtain ⟨hok, -⟩ := ZCert.cok_spec z hc
  simp only [ZCert.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfch⟩, hfcl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨-, -, -, -, -, hfrw, hR, he0, he10, hdm, hrw4, hch32, -, hbin, -, -, -, -⟩ :=
    ZCert.wok_parts hw
  obtain ⟨fch, vch⟩ := of_decodes (decodes_dq hfch)
  obtain ⟨fcl, vcl⟩ := of_decodes (decodes_dq hfcl)
  have hcd : (z.c : ℝ) = dq z.ch + dq z.cl := by unfold ZCert.c; push_cast; ring
  have hR' : (dq z.rw : ℝ) + |(dq z.cl : ℝ)| ≤ z.R := by exact_mod_cast hR
  have hrw4' : (dq z.rw : ℝ) ≤ |(dq z.ch : ℝ)| / 4 := by exact_mod_cast hrw4
  have hch32' : |(dq z.ch : ℝ)| ≤ 32 := by exact_mod_cast hch32
  have hrw0 : (0 : ℝ) ≤ dq z.rw := (abs_nonneg _).trans hin
  -- h1 = x - ch, exact
  have hh1 : Model.roundAt fmt (val x - val (f64w z.ch)) = val x - val (f64w z.ch) := by
    rw [vch]
    have hc2 : |(dq z.ch : ℝ)| ≤ |val x| + |val x - dq z.ch| := by
      have := abs_sub_abs_le_abs_sub (dq z.ch : ℝ) (val x); rw [abs_sub_comm] at this
      linarith only [this]
    have hx2 : |val x - dq z.ch| ≤ |val x| / 2 := by linarith only [hc2, hin, hrw4', abs_nonneg (val x)]
    have gch : OnGrid (dq z.ch : ℝ) := vch ▸ onGrid_val fch
    exact sterbenz_abs (onGrid_val fx) gch hx2
  have fh1 : Fin64 (x - f64w z.ch) := sub_fin fx fch (by
    rw [vch]; have : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hin, hrw4', hch32', this])
  have vh1 : val (x - f64w z.ch) = val x - dq z.ch := by rw [sub_val fh1, hh1, vch]
  set h1 := x - f64w z.ch with hh1d
  have hle : |val x - z.c| ≤ z.R := by
    rw [hcd, show val x - (dq z.ch + dq z.cl) = (val x - dq z.ch) - dq z.cl by ring]
    have := abs_sub (val x - dq z.ch) (dq z.cl : ℝ)
    linarith only [this, hin, hR']
  have hE : (2 : ℝ) ^ (z.e.toNat : ℤ) = 2 ^ z.e.toNat := zpow_natCast _ _
  have _hEn : ((z.e.toNat : ℤ) : ℤ) = z.e := Int.toNat_of_nonneg he0
  by_cases hcl0 : dq z.cl = 0
  · -- `cl = 0`: hs = h1, h2 = 0
    simp only [hcl0, ↓reduceIte] at hbin
    simp only [decide_eq_true_eq] at hbin
    obtain ⟨hb1, hb2⟩ := hbin
    have vcl0 : val (f64w z.cl) = 0 := by rw [vcl, hcl0]; simp
    have fs : Fin64 (h1 - f64w z.cl) := sub_fin fh1 fcl (by
      rw [vcl0, sub_zero, vh1]; have : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [hin, hrw4', hch32', this])
    have vs : val (h1 - f64w z.cl) = val h1 := by
      rw [sub_val fs, vcl0, sub_zero]; exact roundAt_of_onGrid (onGrid_val fh1)
    have fd : Fin64 (h1 - (h1 - f64w z.cl)) := sub_fin fh1 fs (by
      rw [vs, sub_self, abs_zero]; positivity)
    have vd : val (h1 - (h1 - f64w z.cl)) = 0 := by
      rw [sub_val fd, vs, sub_self]; exact roundAt_of_onGrid onGrid_zero
    have fe : Fin64 ((h1 - (h1 - f64w z.cl)) - f64w z.cl) := sub_fin fd fcl (by
      rw [vd, vcl0, sub_zero, abs_zero]; positivity)
    have ve : val ((h1 - (h1 - f64w z.cl)) - f64w z.cl) = 0 := by
      rw [sub_val fe, vd, vcl0, sub_zero]; exact roundAt_of_onGrid onGrid_zero
    have hcz : (z.c : ℝ) = dq z.ch := by rw [hcd]; push_cast [hcl0]; ring
    refine ⟨fs, ?_, fe, ?_, ?_, hle⟩
    · rw [vs, vh1, hcz, ← vh1]; exact (roundAt_of_onGrid (onGrid_val fh1)).symm
    · rw [vs, ve, vh1, hcz, add_zero]
    · -- both on the grid of 2^(e-53)
      have hb1' := qc hb1; push_cast at hb1'
      have hb2' := qc hb2; push_cast at hb2'
      have hp : (0 : ℝ) < 2 ^ z.e.toNat := by positivity
      have hx' : (2 : ℝ) ^ ((z.e.toNat : ℤ) - 1) ≤ |val x| := by
        rw [zpow_sub₀ (by norm_num), hE, zpow_one]
        have := abs_le.1 hin
        rw [abs_of_pos (by linarith only [this.1, hb1', hb2', hp])]
        linarith only [this.1, hb1', hb2']
      have hc' : (2 : ℝ) ^ ((z.e.toNat : ℤ) - 1) ≤ |(dq z.ch : ℝ)| := by
        rw [zpow_sub₀ (by norm_num), hE, zpow_one, abs_of_pos (by linarith only [hb1', hp])]
        linarith only [hb1', hp]
      obtain ⟨k, hk⟩ := grid_sep (onGrid_val fx) (vch ▸ onGrid_val fch) hx' hc'
      have hU := int_ne (two_zpow_pos _) hk (sub_ne_zero.2 (hne hcl0))
      rw [hcz]
      unfold ZCert.dmin; simp only [hcl0, ↓reduceIte]; push_cast
      have : (2 : ℝ) ^ ((z.e.toNat : ℤ) - 1 - 52) = 2 ^ z.e.toNat / 2 ^ 53 := by
        rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), hE]; norm_num; ring_nf
      linarith only [hU, this]
  · simp only [hcl0, ↓reduceIte] at hbin
    simp only [decide_eq_true_eq] at hbin
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hbin
    have hb1' := qc hb1; push_cast at hb1'
    have hb2' := qc hb2; push_cast at hb2'
    have hb3' := qc hb3; push_cast at hb3'
    have hb4' := qc hb4; push_cast at hb4'
    have hdmin : (z.dmin : ℝ) = z.dm := by unfold ZCert.dmin; simp only [hcl0, ↓reduceIte]
    have hx' : (2 : ℝ) ^ (z.e.toNat : ℤ) ≤ |val x| := by
      rw [hE]
      have := abs_sub_abs_le_abs_sub (dq z.ch : ℝ) (val x); rw [abs_sub_comm] at this
      linarith only [this, hin, hb1']
    have hc' : (2 : ℝ) ^ (z.e.toNat : ℤ) ≤ |(dq z.ch : ℝ)| := by rw [hE]; linarith only [hb1', hrw0]
    obtain ⟨k, hk⟩ := grid_sep (onGrid_val fx) (vch ▸ onGrid_val fch) hx' hc'
    have hU52 : (2 : ℝ) ^ ((z.e.toNat : ℤ) - 52) = 2 ^ z.e.toNat / 2 ^ 52 := by
      rw [zpow_sub₀ (by norm_num), hE]; norm_num
    rw [hU52] at hk
    have hcl1 : |val (f64w z.cl)| ≤ 2 ^ z.e.toNat / 2 ^ 53 := by rw [vcl]; exact hb2'
    by_cases hk0 : val x - dq z.ch = 0
    · -- h1 = 0: hs = -cl, h2 = 0
      have vh10 : val h1 = 0 := by rw [vh1, hk0]
      have fs : Fin64 (h1 - f64w z.cl) := sub_fin fh1 fcl (by
        rw [vh10, zero_sub, abs_neg]; have : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
        have : (2 : ℝ) ^ z.e.toNat ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [hcl1, this])
      have vs : val (h1 - f64w z.cl) = -dq z.cl := by
        rw [sub_val fs, vh10, zero_sub, roundAt_of_onGrid (onGrid_neg (onGrid_val fcl)), vcl]
      have fd : Fin64 (h1 - (h1 - f64w z.cl)) := sub_fin fh1 fs (by
        rw [vs, vh10, zero_sub, neg_neg]; rw [← vcl]
        have : (2 : ℝ) ^ z.e.toNat ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [hcl1, this])
      have vd : val (h1 - (h1 - f64w z.cl)) = dq z.cl := by
        rw [sub_val fd, vs, vh10, zero_sub, neg_neg, ← vcl]
        exact roundAt_of_onGrid (onGrid_val fcl)
      have fe : Fin64 ((h1 - (h1 - f64w z.cl)) - f64w z.cl) := sub_fin fd fcl (by
        rw [vd, vcl, sub_self, abs_zero]; positivity)
      have ve : val ((h1 - (h1 - f64w z.cl)) - f64w z.cl) = 0 := by
        rw [sub_val fe, vd, vcl, sub_self]; exact roundAt_of_onGrid onGrid_zero
      have hxc : val x - z.c = -dq z.cl := by rw [hcd]; linarith only [hk0]
      refine ⟨fs, ?_, fe, ?_, ?_, hle⟩
      · rw [vs, hxc, ← vcl]; exact (roundAt_of_onGrid (onGrid_neg (onGrid_val fcl))).symm
      · rw [vs, ve, hxc, add_zero]
      · rw [hxc, abs_neg, hdmin]; exact hb3'
    · have hUle := int_ne (by positivity) hk hk0
      have hts : |val (f64w z.cl)| ≤ |val h1| := by
        rw [vh1]; have : (2 : ℝ) ^ z.e.toNat / 2 ^ 53 ≤ 2 ^ z.e.toNat / 2 ^ 52 := by
          have : (0 : ℝ) < 2 ^ z.e.toNat := by positivity
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [this]
        linarith only [hcl1, hUle, this]
      have hs0 : 1 / 2 ^ 1000 ≤ |val h1| := by
        rw [vh1]; have : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ z.e.toNat / 2 ^ 52 := by
          have : (1 : ℝ) ≤ 2 ^ z.e.toNat := one_le_pow₀ (by norm_num)
          rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [this]
        linarith only [hUle, this]
      obtain ⟨fs, vs, fe, ve⟩ := f2s_sub fh1 fcl (by
        rw [vh1]; have : (2 : ℝ) ^ 64 ≤ 2 ^ 60 * 2 ^ 4 := by norm_num
        linarith only [hin, hrw4', hch32']) hts hs0
      have hxc : val x - z.c = val h1 - val (f64w z.cl) := by rw [hcd, vh1, vcl]; ring
      refine ⟨fs, by rw [vs, hxc], fe, by rw [ve, hxc]; ring, ?_, hle⟩
      rw [hxc, vh1, hdmin, vcl]
      have := abs_sub_abs_le_abs_sub (val x - dq z.ch) (dq z.cl : ℝ)
      linarith only [this, hUle, hb4']

end Mathri.Lgamma
