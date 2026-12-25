/-
The programs of `Mathri.Log1p.F64.NoFma.Fn` on their domain, against `log(1 + x)/L` for the base's `L`
(`LnInst`: `LpInst` with the words of `1/L` and a larger constant of the test):

* `lnCr_spec`: the rounding test gives `RN`, if the slow path does;
* `lnP0_spec`: `h + l` is faithful;
* `lnIn_spec`: the neighbour test encloses strictly, if the slow path does.
-/
module

public import Mathri.Log1p.F64.DDSpec
public import Mathri.Log1p.F64.NoFma.Fn
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.Real

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An instance, as `LpInst`. -/
structure LnInst (e : Bool) (P : LFWords) (W : LNWords) (L : ℝ) (lo : BitVec 64) : Prop where
  base : e = true → L = 1
  lo_le : (if e then 0x3e50000000000000 else 0x3e80000000000000) ≤ lo.toNat
  lo_lt : lo.toNat < 0x7fa0000000000000
  inst : ∃ Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
    LFInst P L Llo Lhi ch cl c0h c0l ∧ LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧
      κ ≤ 13 / 4 ∧ (101 / 100 : ℝ) ≤ κ * L ∧ (cE : ℝ) * L ≤ 7 ∧ |(c0l : ℝ)| * L ≤ 1 / 2 ^ 55 ∧
      63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE ∧
      ∃ (m g : ℕ) (chh c2 : ℚ), e = false → lnOK W c0h c0l m g chh c2 = true

theorem LnInst.lo_le' {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64}
    (hI : LnInst e P W L lo) : 0x3e50000000000000 ≤ lo.toNat := by
  have hl := hI.lo_le
  split_ifs at hl <;> omega

theorem LnInst.tiny {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64}
    (hI : LnInst e P W L lo) : TinyOK e P L := by
  obtain ⟨hb, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, hQ, -, -, -, hcl, -⟩ := hI
  exact tinyOK_lf hb hT hcl hQ

/-- **The kernel on `x`**: what the ends ask for. -/
theorem lnPre {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64} (hI : LnInst e P W L lo)
    {x : Binary64} (hd : lpDom lo x) : ∃ κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
      LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧ 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE ∧
      L ≤ 24 / 10 ∧ (cE : ℝ) * L ≤ 7 ∧
      LFPreN (lfG L) κ (lpnV P (lpOnePlus x).1) (lpnS P (lpOnePlus x).1) (lpnT e P W (lpOnePlus x).1)
        (lfAN e P W (lpOnePlus x).1 (lpOnePlus x).2) (Real.log (1 + val x) / L) ∧
      val (lpnV P (lpOnePlus x).1) * val (lpnV P (lpOnePlus x).1) ≤
        17 / 1000 * (|val (lpnS P (lpOnePlus x).1) + val (lpnT e P W (lpOnePlus x).1)| * L) := by
  have hl' := hI.lo_le'
  obtain ⟨hb, hl, hl2, Llo, Lhi, ch, cl, c0h, c0l, κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hT, hQ, hκ,
    hκL, hcL, -, hcN, m, g, chh, c2, hW⟩ := hI
  obtain ⟨hf, h26, h53, h1, h23⟩ := lpDom_spec hl' hl2 hd
  obtain ⟨fX, fT, k1, k2, k3, hXT⟩ := lpArg hl' hl2 hd
  have hm1 := lp_ge_m1 hf h1
  have hXp : 0 ≤ val (lpOnePlus x).1 := (two_zpow_pos _).le.trans k1
  obtain ⟨-, hL2, -⟩ := lfBase_spec hT.base hT.hL
  refine ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hcN, hL2, hcL, ?_⟩
  rw [← hXT]
  cases e
  · have h24 := log1p_abs_ge (by linarith only [hm1]) (by norm_num) (h23 hl) (by norm_num)
    rw [← hXT] at h24
    exact lfDDgN_pre hT (hW rfl) (by norm_num) hκL fX fT k1 k2 k3 (by linarith only [h24])
  · have hL := hb rfl
    subst hL
    rw [mul_one] at hκL
    obtain ⟨h27, -⟩ := lp_ell hf hm1 h26
    rw [← hXT] at h27
    rw [div_one]
    exact lfDDN_pre hT hκ (by exact_mod_cast (le_trans (by norm_num) hκL : (0 : ℝ) ≤ κ)) fX fT k1 k2
      (k3.trans (mul_le_mul_of_nonneg_right (by linarith only [hκL]) hXp)) h27

/-- **The rounding test**, from a slow path that rounds correctly. -/
theorem lnCr_spec {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64} (hI : LnInst e P W L lo)
    {x slow : Binary64} (hd : lpDom lo x)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (1 + val x) / L)) :
    Fin64 (lnCr e P W x slow) ∧ val (lnCr e P W x slow) = Model.roundAt fmt (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hcN, hL, hcL, hp, hvv⟩ := lnPre hI hd
  unfold lnCr
  dsimp only
  split_ifs with hx
  · exact hs
  · exact lfOutN_spec hQ hcN hp hL hcL hvv hx

/-- **`h + l` is faithful.** -/
theorem lnP0_spec {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64} (hI : LnInst e P W L lo)
    {x : Binary64} (hd : lpDom lo x) : Fin64 ((lnHL e P W x).1 + (lnHL e P W x).2) ∧
      |val ((lnHL e P W x).1 + (lnHL e P W x).2) - Real.log (1 + val x) / L| ≤
        ulp (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hcN, hL, hcL, hp, hvv⟩ := lnPre hI hd
  exact lfHLN_p0 hQ hcN hp hL hcL hvv

/-- **The neighbour test**, from a slow path that encloses strictly. -/
theorem lnIn_spec {e : Bool} {P : LFWords} {W : LNWords} {L : ℝ} {lo : BitVec 64} (hI : LnInst e P W L lo)
    {x : Binary64} {slow : Binary64 × Binary64} (hd : lpDom lo x)
    (hs : EnclX slow.1 slow.2 (Real.log (1 + val x) / L)) :
    EnclX (lnIn e P W x slow).1 (lnIn e P W x slow).2 (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hcN, hL, hcL, hp, hvv⟩ := lnPre hI hd
  exact nbrSelS_enclX (fun ht => lfHLN_in hQ hcN hp hL hcL hvv ht) hs

end Mathri.Log1p
