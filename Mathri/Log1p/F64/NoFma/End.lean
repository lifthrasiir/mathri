/-
The ends of the fast paths of the correctly rounded logarithms without FMA, from the rest `a` up to
`2^-20·|s + t|` (`Mathri.Log.LFPreN`). Each FMA is a product and a sum:

    h = s + t,  v2 = v·v
    q = v2·(v2·(v·P5 + P4) + (v·P3 + P2)) + (v·P1 + P0),  l = v2·q + (((s - h) + t) + a)

The products of the polynomial are small against its sums, so `q` is as good as with FMA; `v2·q` rounds
once more, `B·2^-53·v²` at most, and the test's constant pays for it (`hcN`):

* `lpnHL_spec` (`Mathri.Log1p.F64.NoFma.HL`): `h + l` against the result;
* `lfOutN_spec`: the rounding test, with `e = v2·cE + |h|·2^-69`;
* `lfHLN_p0`: `h + l` is faithful;  `lfHLN_in`: the neighbour test, with `w = w0 - v2·cE`.
-/
module

public import Mathri.Log.F64.CR.NoFma.End
public import Mathri.Log1p.F64.DDEnd
public import Mathri.Log1p.F64.NoFma.HL
import Mathri.F64.Exact
import Mathri.Log2.F64.Kernel

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.LFN (lfQN lfHLN)

set_option exponentiation.threshold 2000

/-- `2^-69`. -/
def wP69 : Nat := 0x3ba0000000000000

/-! ## The Lean model -/

/-- `h + l`, and the test: a word that is `0` when both ends round alike. -/
def lfOutN (P : LFWords) (v s t a : Binary64) : Binary64 × BitVec 64 :=
  let hl := lfHLN P v s t a
  let e := v * v * d64 P.cE + lfAbs hl.1 * d64 wP69
  (hl.1 + hl.2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hl.1 + (hl.2 - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hl.1 + (hl.2 + e))))

/-- The width of the neighbour test. -/
def lfNbrWN (P : LFWords) (v h : Binary64) : Binary64 := nbrHalf wNbrD h - v * v * d64 P.cE

/-- The ends of the neighbour test. -/
def lfNbrN (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  let hl := lfHLN P v s t a
  (hl.1 + (hl.2 - lfNbrWN P v hl.1), hl.1 + (hl.2 + lfNbrWN P v hl.1))

/-! ## The ends -/

/-- `lpnHL_spec` as `hl_real` takes it. -/
private theorem hl_nofma {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    0 ≤ (cE : ℝ) ∧ (cE : ℝ) ≤ 16 ∧
    (52 / 10 * (B : ℝ) + (φ + κ)) + 103 / 100 * B + 1 / 100 ≤ 99 / 100 * cE ∧
    cE * (val v * val v) ≤ 1191 / 10000 * |val s + val t| ∧
      99 / 100 * |val s + val t| ≤ |val (lfHLN P v s t a).1| ∧
      |val (lfHLN P v s t a).1| ≤ 1001 / 1000 * |val s + val t| ∧
      |val (lfHLN P v s t a).2| ≤ 4 / 100 * |val s + val t| ∧
      |val (lfHLN P v s t a).1 + val (lfHLN P v s t a).2 - Y| ≤ |val s + val t| / 2 ^ 56 ∧
      94 / 100 * |val s + val t| ≤ |Y| := by
  obtain ⟨-, -, -, fh, rh, fl, c1, c2⟩ := lpnHL_spec hP H
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hc1 := cast hc1; replace hcN := cast hcN
  replace hφ := cast hφ; replace hκ := cast hκ
  push_cast at hB0 hB1 hc1 hcN hφ hκ
  have hc0 : 0 ≤ (cE : ℝ) := by linarith only [hcN, hB0, hφ, hκ]
  have hC : (52 / 10 * (B : ℝ) + (φ + κ)) + 103 / 100 * B + 1 / 100 ≤ 99 / 100 * cE := by
    linarith only [hcN, hB0]
  exact ⟨hc0, hc1, hC, hl_real (by linarith only [hB0]) hB1 hc0 hC hL (mul_self_nonneg _) hvv hcL rfl
    H.hM0 rh (c1.trans (by linarith only [abs_nonneg (val s + val t)])) c2⟩

/-- **The faithful end.** -/
theorem lfHLN_p0 {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    Fin64 ((lfHLN P v s t a).1 + (lfHLN P v s t a).2) ∧
      |val ((lfHLN P v s t a).1 + (lfHLN P v s t a).2) - Y| ≤ ulp Y := by
  obtain ⟨-, -, -, fh, -, fl, -, -⟩ := lpnHL_spec hP H
  obtain ⟨-, -, -, -, -, h2, hl, hd, hY⟩ := hl_nofma hP hcN H hL hcL hvv
  exact p0_end fh fl ((abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])) (abs_nonneg _) h2 hl hd hY

/-- `v²·cE`. -/
private theorem v2cE {v2 e : Binary64} {W cE M : ℝ} (fv2 : Fin64 v2) (fe : Fin64 e)
    (we : val e = cE / 2 ^ 53) (rv : Rnd (val v2) W) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2 ^ 14) (hc0 : 0 ≤ cE)
    (hc1 : cE ≤ 16) (k1 : cE * W ≤ 1191 / 10000 * M) (hM0 : 1 / 2 ^ 60 ≤ M) :
    Fin64 (v2 * e) ∧ Rnd (val (v2 * e)) (val v2 * (cE / 2 ^ 53)) ∧
      |val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53| ≤ 12 / 100 * M / 2 ^ 105 ∧
      |val v2 * (cE / 2 ^ 53)| ≤ 12 / 100 * M / 2 ^ 53 := by
  have hv2 : |val v2| ≤ 1 := by
    have := (rv.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have he : |cE / 2 ^ 53| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith only [hc1]
  obtain ⟨f, r⟩ := lf_mul fv2 fe (by
    rw [we, abs_mul]; have := mul_le_mul hv2 he (abs_nonneg _) (by norm_num); linarith only [this])
  rw [we] at r
  rw [Rnd, abs_of_nonneg hW0] at rv
  have hd : |val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53| ≤ 12 / 100 * M / 2 ^ 105 := by
    rw [show val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53 = (val v2 - W) * (cE / 2 ^ 53) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ cE / 2 ^ 53)]
    have := mul_le_mul_of_nonneg_right rv (by positivity : 0 ≤ cE / 2 ^ 53)
    linarith only [this, k1, hM0, hc1]
  refine ⟨f, r, hd, ?_⟩
  have := abs_sub_abs_le_abs_sub (val v2 * (cE / 2 ^ 53)) (cE * W / 2 ^ 53)
  rw [abs_of_nonneg (by positivity : 0 ≤ cE * W / 2 ^ 53)] at this
  linarith only [this, hd, k1, hM0]

/-- **The width of the rounding test**, `e = v2·cE + 2^-69·|h|`: small, and more than the error of `h + l`
and the rounding of `l ∓ e`. -/
theorem lfHLN_width {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    let h := (lfHLN P v s t a).1
    let l := (lfHLN P v s t a).2
    let e := v * v * d64 P.cE + lfAbs h * d64 wP69
    Fin64 h ∧ Fin64 l ∧ Fin64 e ∧ 99 / 100 * |val s + val t| ≤ |val h| ∧ |val h| ≤ 1102 ∧
      0 ≤ val e ∧ val e ≤ 1 ∧ val e ≤ 1205 / 10000 / 2 ^ 53 * |val s + val t| ∧
      |val h + val l - Y| + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 190 ≤ val e := by
  intro h l e
  obtain ⟨fv2, rv2, hW1, fh, rh, fl, c1, c2⟩ := lpnHL_spec hP H
  obtain ⟨hc0, hc1, hC, k1, h1, h2, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hM0 := H.hM0
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  push_cast at wE
  obtain ⟨f69, w69⟩ := of_decodes (w := wP69) (q := 1 / 2 ^ 69) (by decide +kernel)
  push_cast at w69
  set M := |val s + val t|
  obtain ⟨fp, rp, dp, bp⟩ := v2cE fv2 fE wE rv2 hW0 hW1 hc0 hc1 k1 hM0
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  have bh : |(|val h|) * (1 / 2 ^ 69 : ℝ)| ≤ 1001 / 1000 * M / 2 ^ 69 := by
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 69)]; linarith only [h2]
  obtain ⟨fw, rw'⟩ := lf_mul fab f69 (by rw [vab, w69]; exact bh.trans (by linarith only [hM1]))
  rw [vab, w69] at rw'
  obtain ⟨ep, up⟩ := rp.abs_le bp
  obtain ⟨ew, uw⟩ := rw'.abs_le bh
  have h3 := abs_add_le (val (v * v * d64 P.cE)) (val (lfAbs h * d64 wP69))
  have bs : |val (v * v * d64 P.cE) + val (lfAbs h * d64 wP69)| ≤ 1201 / 10000 * M / 2 ^ 53 := by
    linarith only [h3, up, uw, hM0]
  obtain ⟨fe, re⟩ := lf_add fp fw (by linarith only [bs, hM1])
  obtain ⟨ee, ue⟩ := re.abs_le bs
  -- `e` from below
  have lo : cE * (val v * val v) / 2 ^ 53 + 198 / 100 / 2 ^ 70 * M ≤ val e := by
    obtain ⟨x1, -⟩ := abs_le.1 ee
    obtain ⟨x2, -⟩ := abs_le.1 ep
    obtain ⟨x3, -⟩ := abs_le.1 ew
    obtain ⟨x4, -⟩ := abs_le.1 dp
    have h1' : (1 - 1 / 2 ^ 52) * M ≤ |val h| := by
      have := abs_sub_abs_le_abs_sub (val s + val t) (val h)
      rw [abs_sub_comm] at this
      rw [Rnd] at rh
      linarith only [this, rh, hM0]
    linarith only [x1, x2, x3, x4, h1', hM0]
  have hcW : 0 ≤ cE * (val v * val v) := mul_nonneg hc0 hW0
  have hCW : (52 / 10 * (B : ℝ) + (φ + κ) + 103 / 100 * B) * (val v * val v) ≤
      99 / 100 * cE * (val v * val v) := by
    refine mul_le_mul_of_nonneg_right ?_ hW0; linarith only [hC]
  have ha := le_abs_self (val e)
  have h4 : |val h| ≤ 1102 := (rh.abs_le le_rfl).2.trans (by linarith only [hM1])
  refine ⟨fh, fl, fe, h1, h4, by linarith only [lo, hcW, hM0], by linarith only [ha, ue, hM1],
    by linarith only [ha, ue, hM0], ?_⟩
  linarith only [ha, c1, ue, lo, c2, hCW, hM0, hcW]

/-- **The rounding test**: where it passes, `h + l` is `RN(Y)`. -/
theorem lfOutN_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L))
    (hx : ¬ 0 < (lfOutN P v s t a).2.toNat) :
    Fin64 (lfOutN P v s t a).1 ∧ val (lfOutN P v s t a).1 = Model.roundAt fmt Y := by
  obtain ⟨fh, fl, fe, -, h2, w0, w1, -, w3⟩ := lfHLN_width hP hcN H hL hcL hvv
  obtain ⟨-, -, -, -, -, -, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  unfold lfOutN at hx ⊢
  dsimp only at hx ⊢
  exact ziv_mid fh fl fe le_rfl w0 w1 (by linarith only [hl, hM1]) (by linarith only [h2])
    (by linarith only [w3]) (lf_eq_of_xor hx)

/-- **The interval end.** -/
theorem lfHLN_in {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L))
    (ht : nbrOKS (lfNbrN P v s t a).1 (lfNbrN P v s t a).2) :
    EnclX (lfNbrN P v s t a).1 (lfNbrN P v s t a).2 Y := by
  obtain ⟨fv2, rv2, hW1, fh, -, fl, c1, c2⟩ := lpnHL_spec hP H
  obtain ⟨hc0, hc1, hC, k1, h1, h2, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hM0 := H.hM0
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  push_cast at wE
  unfold lfNbrN at ht ⊢
  dsimp only at ht ⊢
  obtain ⟨fw0, i, vw0, i1, i2, hq9⟩ := wNbrD_spec fh hM0 hM1 h1 h2
  have hq := two_zpow_pos i
  obtain ⟨fp, rp, -, bp⟩ := v2cE fv2 fE wE rv2 hW0 hW1 hc0 hc1 k1 hM0
  obtain ⟨ep, up⟩ := rp.abs_le bp
  have b0 : |val (nbrHalf wNbrD (lfHLN P v s t a).1)| ≤ 2 ^ i := by
    rw [vw0, abs_of_nonneg (mul_nonneg hq.le (by norm_num))]; linarith only [hq]
  have h3 := abs_sub (val (nbrHalf wNbrD (lfHLN P v s t a).1)) (val (v * v * d64 P.cE))
  have b1 : |val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)| ≤ 13 / 10 * 2 ^ i := by
    linarith only [h3, b0, up, i2, h1, hM0]
  obtain ⟨fw, vw⟩ := sub_ok fw0 fp (by linarith only [b1, hq9])
  have rw' := rn_err (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE))
  rw [← vw] at rw'
  obtain ⟨g1, g2, g3⟩ := width_real (w := val (lfNbrWN P v (lfHLN P v s t a).1)) hc0 hc1 hC hW0 hM0 k1 h1
    i2 rv2 vw0 (by
      have h4 := abs_sub (val (lfNbrWN P v (lfHLN P v s t a).1) -
        (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)))
        (val (v * v * d64 P.cE) - val (v * v) * (cE / 2 ^ 53))
      rw [show val (lfNbrWN P v (lfHLN P v s t a).1) -
        (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)) -
        (val (v * v * d64 P.cE) - val (v * v) * (cE / 2 ^ 53)) =
        val (lfNbrWN P v (lfHLN P v s t a).1) - (-val (v * v) * (cE / 2 ^ 53) +
          val (nbrHalf wNbrD (lfHLN P v s t a).1)) by ring] at h4
      unfold lfNbrWN at h4 ⊢
      linarith only [h4, rw', b1, ep, i2, h1, hM0, hq]) c2
  exact in_end fh fl fw hM0 hM1 h1 h2 hl i1
    (c1.trans (by linarith only [abs_nonneg (val s + val t)])) g1 g2 g3 ht

end Mathri.Log
