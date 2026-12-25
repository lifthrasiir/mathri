/-
The logarithm of the fast paths of the binary64 powers as straight-line programs (`SL`), with FMA (`fsOps`) and
without (`fsOpsN`), and their certificates. `Mod nf os …`: `os` computes `fsQ nf`, `r²`, `fsW nf` and `fsSh`; without
FMA, Dekker's product gives the same error of `r·C1` as the FMA in the straight-line program (`pe_eq`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.DdSL
public import Mathri.Pow.F64.CR.FastPoly
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Pow.F64.Fs.LogOps

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Fs

set_option exponentiation.threshold 2000

/-- The operations before the last FMA. -/
def fsOps : List SL.Op := sl% [r, s0, ll] {
  (ph, pe) := r * 0x3ff71547652b82fe;
  f := fma(r, 0x3c7777d0ffda0d24, ll);
  (sh, b) := s0 + ph;
  a := pe + f;
  w := a + b;
  r2 := r * r;
  q1 := fma(r, 0x3fca61877a79616a, 0xbfcec71d56381d83);
  q2 := fma(r, 0x3fd2776c50edc88e, 0xbfd7154765297520);
  q3 := fma(r, 0x3fdec709dc3a03fe, 0xbfe71547652b82fe);
  q4 := fma(r2, q1, q2);
  q := fma(r2, q4, q3);
}

/-- Without FMA, but for the error of the product, which is that of the FMA. -/
def fsOpsN : List SL.Op := sl% [r, s0, ll] {
  (ph, pe) := r * 0x3ff71547652b82fe;
  g := r * 0x3c7777d0ffda0d24;
  f := g + ll;
  (sh, b) := s0 + ph;
  a := pe + f;
  w := a + b;
  r2 := r * r;
  p1 := r * 0x3fca61877a79616a;
  q1 := p1 + 0xbfcec71d56381d83;
  p2 := r * 0x3fd2776c50edc88e;
  q2 := p2 + 0xbfd7154765297520;
  p3 := r * 0x3fdec709dc3a03fe;
  q3 := p3 + 0xbfe71547652b82fe;
  p4 := r2 * q1;
  q4 := p4 + q2;
  p5 := r2 * q4;
  q := p5 + q3;
}

/-- The value `i` of a run. -/
def nth (os : List SL.Op) (r s0 ll : Binary64) (i : ℕ) : Binary64 :=
  (SL.run os [ll, s0, r]).getD i (SL.word 0)

private theorem m0 (r s0 ll : Binary64) : nth fsOps r s0 ll 0 = fsQ false r (r * r) := rfl
private theorem m5 (r s0 ll : Binary64) : nth fsOps r s0 ll 5 = r * r := rfl
private theorem m6 (r s0 ll : Binary64) : nth fsOps r s0 ll 6 = fsW false r s0 ll := rfl
private theorem m9 (r s0 ll : Binary64) : nth fsOps r s0 ll 9 = fsSh r s0 := rfl
private theorem k0 (r s0 ll : Binary64) : nth fsOpsN r s0 ll 0 = fsQ true r (r * r) := rfl
private theorem k5 (r s0 ll : Binary64) : nth fsOpsN r s0 ll 10 = r * r := rfl
private theorem k6 (r s0 ll : Binary64) : nth fsOpsN r s0 ll 11 =
    (ExecFloat.Binary.fma r (d64 wC1h) (-(r * d64 wC1h)) + (r * d64 wC1l + ll)) +
      (r * d64 wC1h - ((s0 + r * d64 wC1h) - s0)) := rfl
private theorem k9 (r s0 ll : Binary64) : nth fsOpsN r s0 ll 14 = fsSh r s0 := rfl

attribute [local irreducible] SL.run

private theorem cw (w : ℕ) (q : ℚ) (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

/-- The ideals: `sh + w` is the sum without the quadratic part. -/
def Ideal (os : List SL.Op) (i0 i5 i6 i9 : ℕ) : Prop := ∀ (xs : List Binary64) (ll s0 r : ℝ),
    (SL.irun os xs [ll, s0, r]).getD i0 0 = fQ r ∧ (SL.irun os xs [ll, s0, r]).getD i5 0 = r * r ∧
      (SL.irun os xs [ll, s0, r]).getD i9 0 + (SL.irun os xs [ll, s0, r]).getD i6 0 =
        s0 + ll + r * (3248660424278399 / 2251799813685248 +
          1651415998432073 / 81129638414606681695789005144064)

private theorem ideal : Ideal fsOps 0 5 6 9 := by
  intro xs ll s0 r
  obtain ⟨ps, h⟩ := SL.irun_eq fsOps xs [ll, s0, r]
  rw [h]
  simp only [fsOps, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3ff71547652b82fe (3248660424278399 / 2251799813685248) (by decide +kernel),
    cw 0x3c7777d0ffda0d24 (1651415998432073 / 81129638414606681695789005144064) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3a03fe (4331547232371199 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7154765297520 (-203041276513193 / 562949953421312) (by decide +kernel),
    cw 0x3fd2776c50edc88e (2598928339362887 / 9007199254740992) (by decide +kernel),
    cw 0xbfcec71d56381d83 (-8663178115816835 / 36028797018963968) (by decide +kernel),
    cw 0x3fca61877a79616a (3712791948865717 / 18014398509481984) (by decide +kernel)]
  unfold fQ
  push_cast
  exact ⟨by ring, trivial, by ring⟩

private theorem idealN : Ideal fsOpsN 0 10 11 14 := by
  intro xs ll s0 r
  obtain ⟨ps, h⟩ := SL.irun_eq fsOpsN xs [ll, s0, r]
  rw [h]
  simp only [fsOpsN, SL.irunG, SL.Op.idealG, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [cw 0x3ff71547652b82fe (3248660424278399 / 2251799813685248) (by decide +kernel),
    cw 0x3c7777d0ffda0d24 (1651415998432073 / 81129638414606681695789005144064) (by decide +kernel),
    cw 0xbfe71547652b82fe (-3248660424278399 / 4503599627370496) (by decide +kernel),
    cw 0x3fdec709dc3a03fe (4331547232371199 / 9007199254740992) (by decide +kernel),
    cw 0xbfd7154765297520 (-203041276513193 / 562949953421312) (by decide +kernel),
    cw 0x3fd2776c50edc88e (2598928339362887 / 9007199254740992) (by decide +kernel),
    cw 0xbfcec71d56381d83 (-8663178115816835 / 36028797018963968) (by decide +kernel),
    cw 0x3fca61877a79616a (3712791948865717 / 18014398509481984) (by decide +kernel)]
  unfold fQ
  push_cast
  exact ⟨by ring, trivial, by ring⟩

/-! ## The certificates -/

def aR : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 120⟩
def aZ : SL.AV := ⟨0, 0, 0, 0, 0⟩
def aW : SL.AV := ⟨2 ^ 204, 0, 0, 1, 1074⟩
def aS : SL.AV := ⟨1100 * 2 ^ 256, 1439 * 2 ^ 256 / 256000, 0, 0, 42⟩
def aT : SL.AV := ⟨2 ^ 215, 0, 0, 0, 1074⟩
def cfg : SL.Cfg := ⟨3 * 2 ^ 246, 61⟩

/-- The certificates: around `1`, where `s0 = 0`, then elsewhere. -/
structure Cert (os : List SL.Op) (i0 i5 i6 i9 : ℕ) : Prop where
  c0 : SL.chk cfg os [aW, aZ, aR] i0 0 (3 * 2 ^ 254) 0 (2 ^ 203 + 2 ^ 197) = true
  c5 : SL.chk cfg os [aW, aZ, aR] i5 2 (2 ^ 256) 0 (2 ^ 203 + 2 ^ 190) = true
  c6 : SL.chk cfg os [aW, aZ, aR] i6 1 (2 ^ 206) 0 (2 ^ 157) = true
  c9 : SL.chk cfg os [aW, aZ, aR] i9 1 (145 * 2 ^ 256 / 100) (144 * 2 ^ 256 / 100) 0 = true
  n0 : SL.chk cfg os [aT, aS, aR] i0 0 (3 * 2 ^ 254) 0 (2 ^ 203 + 2 ^ 197) = true
  n5 : SL.chk cfg os [aT, aS, aR] i5 2 (2 ^ 256) 0 (2 ^ 203 + 2 ^ 190) = true
  n6 : SL.chk cfg os [aT, aS, aR] i6 0 (2 ^ 216) 0 (2 ^ 164) = true
  n9 : SL.chk cfg os [aT, aS, aR] i9 0 (1101 * 2 ^ 256) (2 ^ 246) 0 = true

private theorem cert : Cert fsOps 0 5 6 9 := by constructor <;> decide +kernel
private theorem certN : Cert fsOpsN 0 10 11 14 := by constructor <;> decide +kernel

/-- `os` computes `fsQ nf`, `r²`, `fsW nf` and `fsSh`. -/
structure Mod (nf : Bool) (os : List SL.Op) (i0 i5 i6 i9 : ℕ) : Prop where
  id : Ideal os i0 i5 i6 i9
  ce : Cert os i0 i5 i6 i9
  q : ∀ r s0 ll : Binary64, nth os r s0 ll i0 = fsQ nf r (r * r)
  r2 : ∀ r s0 ll : Binary64, nth os r s0 ll i5 = r * r
  sh : ∀ r s0 ll : Binary64, nth os r s0 ll i9 = fsSh r s0
  w : ∀ {r s0 ll : Binary64}, Fin64 r → Fin64 s0 → Fin64 ll → |val r| ≤ 3 / 1024 →
    (val r = 0 ∨ 1 / 2 ^ 61 ≤ |val r|) → |val s0| ≤ 1100 → |val ll| ≤ 1 → Fin64 (nth os r s0 ll i6) →
    Fin64 (fsW nf r s0 ll) ∧ val (fsW nf r s0 ll) = val (nth os r s0 ll i6)

theorem mod : Mod false fsOps 0 5 6 9 :=
  ⟨ideal, cert, m0, m5, m9, fun {r s0 ll} _ _ _ _ _ _ _ f => by rw [m6] at f ⊢; exact ⟨f, rfl⟩⟩

theorem C1_val : Fin64 (d64 wC1h) ∧ val (d64 wC1h) = 3248660424278399 / 2251799813685248 := by
  have := of_decodes (w := wC1h) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Dekker's product and the FMA give the same error of `r·C1`. -/
private theorem pe_eq {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 3 / 1024)
    (rge : val r = 0 ∨ 1 / 2 ^ 61 ≤ |val r|) : Fin64 (pdTP true r (d64 wC1h) (r * d64 wC1h)) ∧
      Fin64 (pdTP false r (d64 wC1h) (r * d64 wC1h)) ∧
      val (pdTP true r (d64 wC1h) (r * d64 wC1h)) = val (pdTP false r (d64 wC1h) (r * d64 wC1h)) ∧
      |val (pdTP true r (d64 wC1h) (r * d64 wC1h))| ≤ 1 := by
  obtain ⟨fC, vC⟩ := C1_val
  have aC : |val (d64 wC1h)| ≤ 2 := by rw [vC, abs_of_pos (by norm_num)]; norm_num
  have aP := pm hr aC
  obtain ⟨fP, f1, e1⟩ := pdTP_spec true fr fC (hr.trans (by norm_num)) (aC.trans (by norm_num)) (aP.trans (by norm_num))
  obtain ⟨-, f2, -⟩ := pdTP_spec false fr fC (hr.trans (by norm_num)) (aC.trans (by norm_num)) (aP.trans (by norm_num))
  have vP := mul_val fP
  have eP := weaken_η (roundAt_err (val r * val (d64 wC1h)))
  rw [← vP] at eP
  refine ⟨f1, f2, ?_, ?_⟩
  swap
  · have a := abs_le_of_sub e1
    rw [abs_sub_comm] at eP
    linarith only [a, eP, aP]
  have v2 : val (pdTP false r (d64 wC1h) (r * d64 wC1h)) = val r * val (d64 wC1h) - val (r * d64 wC1h) := by
    have e : val r * val (d64 wC1h) + val (-(r * d64 wC1h)) = val r * val (d64 wC1h) - val (r * d64 wC1h) := by
      rw [val_neg fP]; ring
    refine (fma_exact f2 ?_).trans e
    rw [e, vP]
    rcases rge with h | h
    · rw [h, zero_mul, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    · rw [← neg_sub]
      refine onGrid_neg (mul_err_onGrid (onGrid_val fr) (onGrid_val fC) (Ea := -61) (Eb := 0) ?_ ?_ (by norm_num))
      · rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num]; exact h
      · rw [vC, abs_of_pos (by norm_num)]; norm_num
  rw [v2]
  rcases rge with h | h
  · obtain ⟨-, -, a, b⟩ := dkP_zero fr fC ((hr.trans (by norm_num)).trans_lt (by norm_num : (1 : ℝ) < 2 ^ (65 : ℤ)))
      (aC.trans_lt (by norm_num)) (.inl h)
    exact a.trans (by rw [h, b]; ring)
  · exact (dkP_spec fr fC (le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -61))
      (by norm_num)) h) (hr.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))))
      (by rw [vC, abs_of_pos (by norm_num)]; exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (by norm_num))
      (aC.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
      (aP.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))))).2.2

theorem modN : Mod true fsOpsN 0 10 11 14 := by
  refine ⟨idealN, certN, k0, k5, k9, fun {r s0 ll} fr fs fl hr rge hs hl => ?_⟩
  rw [k6]
  obtain ⟨p1, p2, pv, pb⟩ := pe_eq fr hr rge
  have cl : Fin64 (d64 wC1l) ∧ |val (d64 wC1l)| ≤ 1 := by
    have := of_decodes (w := wC1l) (q := 1651415998432073 / 81129638414606681695789005144064) (by decide +kernel)
    exact ⟨this.1, by rw [this.2, abs_of_pos (by norm_num)]; norm_num⟩
  obtain ⟨fg, -, bg⟩ := rn_mul fr cl.1 hr cl.2 (by norm_num)
  obtain ⟨ff, -, bf⟩ := rn_add fg fl bg hl (by norm_num)
  obtain ⟨fa, -, ba⟩ := rn_add p1 ff pb bf (by norm_num)
  obtain ⟨fa', -, -⟩ := rn_add (A := 1) p2 ff (by rw [← pv]; exact pb) bf (by norm_num)
  have va : val (pdTP true r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll)) =
      val (pdTP false r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll)) := by
    rw [add_val fa, add_val fa', pv]
  intro f
  change Fin64 (pdTP false r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll) + _) at f
  change Fin64 (pdTP true r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll) + _) ∧
    val (pdTP true r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll) + _) =
      val (pdTP false r (d64 wC1h) (r * d64 wC1h) + (r * d64 wC1l + ll) + _)
  obtain ⟨fC, vC⟩ := C1_val
  obtain ⟨fp, -, bp⟩ := rn_mul fr fC hr (B := 2) (by rw [vC, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
  obtain ⟨fh, -, bh⟩ := rn_add fs fp hs bp (by norm_num)
  obtain ⟨fd, -, bd⟩ := rn_sub fh fs bh hs (by norm_num)
  obtain ⟨fb, -, bb⟩ := rn_sub fp fd bp bd (by norm_num)
  obtain ⟨fw, -, -⟩ := rn_add fa fb ba bb (by norm_num)
  exact ⟨fw, by rw [add_val fw, add_val f, va]⟩

end Mathri.Pow.F64.Fs.LogOps
