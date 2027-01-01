/-
The kernel and the rounding test of the `cr` fast paths of the binary64 logarithms in any rounding
mode (`Mathri.Log.lcrEnd`): from `v`, `s`, `t` and `a` close to the result `Y` (`LCRFront`), NaN or
`Y` rounded in the mode (`lcrEnd_spec`).
-/
module

public import Mathri.Log.F64.AnyMode.CrFn
public import Mathri.Log.F64.AnyMode.CrErr
public import Mathri.Log.F64.CR.FastPoly
public import Mathri.F64.ModeOut
import Mathri.F64.ModeZiv
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Operations in any mode -/

theorem lcr_rnd (m : Mode) (z : ℝ) : RndM (Model.roundAt fmt z m) z := by
  have h := roundAtM_err m z
  rw [u_eq] at h
  have h2 : 2 * η ≤ 1 / 2 ^ 199 := by
    have := η_le
    linarith only [this, show (2 : ℝ) * (1 / 2 ^ 200) = 1 / 2 ^ 199 by norm_num]
  have h3 : (2 : ℝ) * (1 / 9007199254740992) * |z| = |z| / 2 ^ 52 := by ring
  rw [h3] at h
  exact h.trans (by linarith only [h2])

private theorem big13 : (2 : ℝ) ^ 13 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem lcr_fma (m : Mode) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    {A B C : ℝ} (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 13) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      RndM (val (ExecFloat.Binary.fma a b c m)) (val a * val b + val c) := by
  have h1 := abs_add_le (val a * val b) (val c)
  rw [abs_mul] at h1
  have h2 := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  obtain ⟨f, v⟩ := fmaM_val m fa fb fc (le_trans (by linarith only [h1, h2, hc, h]) big13)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

theorem lcr_add (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 13) : Fin64 (ExecFloat.Binary.add a b m) ∧
      RndM (val (ExecFloat.Binary.add a b m)) (val a + val b) := by
  obtain ⟨f, v⟩ := addM_spec m fa fb (h.trans big13)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

theorem lcr_mul (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 13) : Fin64 (ExecFloat.Binary.mul a b m) ∧
      RndM (val (ExecFloat.Binary.mul a b m)) (val a * val b) := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (h.trans big13)
  exact ⟨f, by rw [v]; exact lcr_rnd m _⟩

/-! ## The test -/

/-- **The test**: NaN or `Y` rounded in the mode. -/
theorem lcrTest_spec (m : Mode) {h l e : Binary64} {Y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (fe : Fin64 e) (hy : |val h + val l - Y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1)
    (hl : |val l| ≤ 1) (hH : |val h| ≤ 2 ^ 11)
    (hm : δ + (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ val e)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y|) (h2 : |Y| ≤ 2 ^ (900 : ℤ)) :
    lcrTest m h l e = altNaN64 ∨ IsRound m Y (lcrTest m h l e) := by
  unfold lcrTest
  dsimp only
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  have hsb : |val l - val e| ≤ 2 := by
    have := abs_sub (val l) (val e); rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]
  have hab : |val l + val e| ≤ 2 := by
    have := abs_add_le (val l) (val e); rw [abs_of_nonneg he0] at this
    linarith only [this, hl, he1]
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 13 → |x| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big13
  obtain ⟨fs, vs⟩ := subM_spec m fl fe (big (hsb.trans (by norm_num)))
  obtain ⟨fa, va⟩ := addM_spec m fl fe (big (hab.trans (by norm_num)))
  have rs := lcr_rnd m (val l - val e)
  have ra := lcr_rnd m (val l + val e)
  rw [← vs] at rs
  rw [← va] at ra
  set s := ExecFloat.Binary.sub l e m
  set a := ExecFloat.Binary.add l e m
  have hb : ∀ z : ℝ, |z| ≤ |val l| + val e → (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≥
      |z| / 2 ^ 52 + 1 / 2 ^ 199 := fun z hz => by
    have := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    linarith only [this]
  have ds : |val s - (val l - val e)| ≤ (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 :=
    rs.trans (hb _ (by
      have := abs_sub (val l) (val e); rwa [abs_of_nonneg he0] at this))
  have da : |val a - (val l + val e)| ≤ (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 :=
    ra.trans (hb _ (by
      have := abs_add_le (val l) (val e); rwa [abs_of_nonneg he0] at this))
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  obtain ⟨s1, s2⟩ := abs_le.1 ds
  obtain ⟨a1, a2⟩ := abs_le.1 da
  have hlo : val h + val s ≤ Y := by linarith only [y2, s2, hm]
  have hhi : Y ≤ val h + val a := by linarith only [y1, a1, hm]
  have l1 := abs_le.1 hl
  have h1' := abs_le.1 hH
  have q : (|val l| + val e) / 2 ^ 52 + 1 / 2 ^ 199 ≤ 1 := by linarith only [hl, he1]
  obtain ⟨f1, v1⟩ := addM_spec m fh fs (big (abs_le.2
    ⟨by linarith only [h1'.1, s1, l1.1, he1, q], by linarith only [h1'.2, s2, l1.2, he0, q]⟩))
  obtain ⟨-, v2⟩ := addM_spec m fh fa (big (abs_le.2
    ⟨by linarith only [h1'.1, a1, l1.1, he0, q], by linarith only [h1'.2, a2, l1.2, he1, q]⟩))
  have heq : val (ExecFloat.Binary.add h s m) = val (ExecFloat.Binary.add h a m) := by
    have h3 := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at h3
    rw [Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h3
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add h s m), h3,
      ExecFloat.Binary.ofNatBits_toNatBits]
  refine isRound_mid f1 ?_ h1 h2
  rw [v1, v2] at heq
  rw [v1]
  exact (roundAtM_squeeze m hlo hhi heq).symm

/-! ## The kernel -/

/-- What the kernel needs of `v`, `s`, `t` and `a`, for a result `Y`. -/
structure LCRFront (L : ℝ) (v s t a : Binary64) (Y : ℝ) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  hts : val s = 0 ∨ |val t| ≤ |val s|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  hvM : val v * val v ≤ |val s + val t| / 24
  ha : |val a| ≤ |val s + val t| / 2 ^ 22
  hY : |val s + val t + val a + lfG L (val v) - Y| ≤
    |val s + val t| / 2 ^ 70 + |val s + val t| / 2 ^ 75

/-- What the kernel needs of `v`, `s`, `t` and `a` by themselves. -/
structure LCRPre (v s t a : Binary64) : Prop where
  fv : Fin64 v
  fs : Fin64 s
  ft : Fin64 t
  fa : Fin64 a
  hv : |val v| ≤ 23 / 4000
  hsg : ∃ n : ℤ, val s = n * 2 ^ (-42 : ℤ)
  hsb : |val s| ≤ 1100
  htb : |val t| ≤ 1
  hts : val s = 0 ∨ |val t| ≤ |val s|
  hM0 : 1 / 2 ^ 60 ≤ |val s + val t|
  hvM : val v * val v ≤ |val s + val t| / 24
  ha : |val a| ≤ |val s + val t| / 2 ^ 22

theorem LCRFront.pre {L : ℝ} {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y) :
    LCRPre v s t a :=
  ⟨F.fv, F.fs, F.ft, F.fa, F.hv, F.hsg, F.hsb, F.htb, F.hts, F.hM0, F.hvM, F.ha⟩

/-- What the kernel gives: `h`, `l` and `e` for the test, and the error of `h + l`. -/
structure LCRHL (m : Mode) (P : LFWords) (cE2 : Nat) (B φ cE : ℝ) (v s t a : Binary64)
    (Y : ℝ) : Prop where
  fh : Fin64 (lcrH m s t)
  fl : Fin64 (lcrL m P v s t a)
  fe : Fin64 (lcrE m cE2 v (lcrH m s t))
  he0 : 0 ≤ val (lcrE m cE2 v (lcrH m s t))
  he1 : val (lcrE m cE2 v (lcrH m s t)) ≤ 1
  hl : |val (lcrL m P v s t a)| ≤ 1
  hH : |val (lcrH m s t)| ≤ 2 ^ 11
  hm : |val (lcrH m s t) + val (lcrL m P v s t a) - Y| +
    (|val (lcrL m P v s t a)| + val (lcrE m cE2 v (lcrH m s t))) / 2 ^ 52 + 1 / 2 ^ 199 ≤
      val (lcrE m cE2 v (lcrH m s t))
  h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y|
  h2 : |Y| ≤ 2 ^ (900 : ℤ)
  /-- the bounds behind these, for other tests -/
  hh : RndM (val (lcrH m s t)) (val s + val t)
  hE : |val (lcrH m s t) + val (lcrL m P v s t a) - Y| ≤
    (83 / 10 * B + φ) / 2 ^ 53 * (val v * val v) + (1 / 2 ^ 70 + 1 / 2 ^ 72) * |val s + val t|
  hL : |val (lcrL m P v s t a)| ≤ 103 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 20
  e0 : cE * (val v * val v) / 2 ^ 52 * (1 - 1 / 2 ^ 49) +
    |val s + val t| / 2 ^ 69 * (1 - 1 / 2 ^ 47) ≤ val (lcrE m cE2 v (lcrH m s t))
  e1 : val (lcrE m cE2 v (lcrH m s t)) ≤
    cE * (val v * val v) / 2 ^ 51 + |val s + val t| / 2 ^ 68

/-- The test on them. -/
theorem LCRHL.test {m : Mode} {P : LFWords} {cE2 : Nat} {B φ cE : ℝ}
    {v s t a : Binary64} {Y : ℝ} (H : LCRHL m P cE2 B φ cE v s t a Y) :
    lcrEnd m P cE2 v s t a = altNaN64 ∨ IsRound m Y (lcrEnd m P cE2 v s t a) :=
  lcrTest_spec m H.fh H.fl H.fe le_rfl H.he0 H.he1 H.hl H.hH H.hm H.h1 H.h2

/-- The test on `-h` and `-l`, for `-Y`. -/
theorem LCRHL.testNeg {m : Mode} {P : LFWords} {cE2 : Nat} {B φ cE : ℝ}
    {v s t a : Binary64} {Y : ℝ} (H : LCRHL m P cE2 B φ cE v s t a Y) :
    lcrTest m (-lcrH m s t) (-lcrL m P v s t a) (lcrE m cE2 v (lcrH m s t)) = altNaN64 ∨
      IsRound m (-Y) (lcrTest m (-lcrH m s t) (-lcrL m P v s t a) (lcrE m cE2 v (lcrH m s t))) := by
  have eh := val_neg H.fh
  have el := val_neg H.fl
  refine lcrTest_spec m (neg_fin H.fh) (neg_fin H.fl) H.fe le_rfl H.he0 H.he1
    (by rw [el, abs_neg]; exact H.hl) (by rw [eh, abs_neg]; exact H.hH) ?_
    (by rw [abs_neg]; exact H.h1) (by rw [abs_neg]; exact H.h2)
  rw [eh, el, abs_neg, show ∀ x y z : ℝ, -x + -y - -z = -(x + y - z) from fun _ _ _ => by ring,
    abs_neg]
  exact H.hm

set_option maxRecDepth 8000 in
/-- **The kernel**, for any `G` near the polynomial and `Y` near `s + t + a + G`. -/
theorem lcrEnd_gen (m : Mode) {P : LFWords} {G0 : ℝ → ℝ} {κ B φ0 cE0 p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G0 κ B φ0 cE0 p0 p1 p2 p3 p4 p5) {cE2 : Nat} {cE : ℚ} {φ G : ℝ}
    (hφ : 0 ≤ φ) (hc1 : (cE : ℝ) ≤ 16) (hc : 52 / 10 * (B : ℝ) + φ + 1 / 100 ≤ 99 / 100 * cE)
    {v s t a : Binary64} {Y : ℝ} (F : LCRPre v s t a)
    (hG : |val v * val v * quintR p0 p1 p2 p3 p4 p5 (val v) - G| ≤
      φ / 2 ^ 53 * (val v * val v))
    (hY : |val s + val t + val a + G - Y| ≤
      |val s + val t| / 2 ^ 70 + |val s + val t| / 2 ^ 75) :
    (decodes cE2 (2 * cE / 2 ^ 53) = true → LCRHL m P cE2 B φ cE v s t a Y) ∧
      (m = .down ∨ m = .up ∨ m = .towardZero → ∀ ω : ℝ, val v * val v ≤ |val s + val t| / ω →
        0 < ω → (83 / 10 * (B : ℝ) + φ) / ω ≤ 10 / 24 →
        Fin64 (fixDD m (lcrH m s t) (lcrL m P v s t a)) ∧
          |val (fixDD m (lcrH m s t) (lcrL m P v s t a)) - Y| ≤ ulp Y) := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, hts, hM0, hvM, ha⟩ := F
  -- the constants
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  obtain ⟨f69, w69⟩ := of_decodes (w := lcrW69) (q := 1 / 2 ^ 69) (by decide +kernel)
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5 w69
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  -- `h` and `e1`
  set st := val s + val t with hst
  have hst1 : |st| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  obtain ⟨fh, rh⟩ := lcr_add m fs ft (hst1.trans (by norm_num))
  have hh1 := (rh.abs_le (le_refl |val s + val t|)).2
  have hH : |val (ExecFloat.Binary.add s t m)| ≤ 1102 := by
    rw [← hst] at hh1; linarith only [hh1, hst1]
  have hg : OnGrid (val s - val (ExecFloat.Binary.add s t m)) := by
    rw [(addM_spec m fs ft (hst1.trans (by norm_num))).2]
    rcases eq_or_ne (val s) 0 with h0 | h0
    · rw [h0, zero_add, roundAtM_of_onGrid m (onGrid_val ft), zero_sub]
      exact onGrid_neg (onGrid_val ft)
    · have hts' := hts.resolve_left h0
      refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val ft) hts' ?_
      obtain ⟨n, hn⟩ := hsg
      have hn0 : n ≠ 0 := by
        intro h; rw [h, Int.cast_zero, zero_mul] at hn; exact h0 hn
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h2 : (2 : ℝ) ^ (-42 : ℤ) ≤ |val s| := by
        rw [hn, abs_mul, abs_of_pos (two_zpow_pos _)]
        exact le_mul_of_one_le_left (two_zpow_pos _).le h1
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h2
  set h := ExecFloat.Binary.add s t m with hhd
  obtain ⟨fd, vd⟩ := subM_exact m fs fh (by
    have := abs_sub (val s) (val h)
    exact le_trans (show |val s - val h| ≤ 2 ^ 13 by linarith only [this, hsb, hH]) big13) hg
  have hd1 : val (ExecFloat.Binary.sub s h m) + val t = st - val h := by rw [vd, hst]; ring
  have hsmall : |st - val h| ≤ 1 := by
    have h1 := (rh.abs_le (le_refl |val s + val t|)).1
    rw [← hst] at h1
    rw [abs_sub_comm]; linarith only [h1, hst1]
  obtain ⟨fe1, re1⟩ := lcr_add m fd ft (by rw [hd1]; exact hsmall.trans (by norm_num))
  rw [hd1] at re1
  set e1 := ExecFloat.Binary.add (ExecFloat.Binary.sub s h m) t m with he1d
  have be1 : |val e1| ≤ 2 := by
    have := (re1.abs_le hsmall).2; linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst1]
  obtain ⟨fl0, rl0⟩ := lcr_add m fe1 fa (by
    have := abs_add_le (val e1) (val a)
    exact le_trans this (by linarith only [be1, ba]))
  set l0 := ExecFloat.Binary.add e1 a m with hl0d
  have bl0 : |val l0| ≤ 4 := by
    have := (rl0.abs_le (X := 3) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  -- `v²`
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hv1 : |val v| ≤ 1 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lcr_mul m fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  set v2 := ExecFloat.Binary.mul v v m with hv2d
  have hv2 : |val v2| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  -- the quintic
  have ge : ∀ {x : Binary64} {q : ℚ}, val x = q → |(q : ℝ)| ≤ B → |val x| ≤ 1 :=
    fun h1 h2 => by rw [h1]; exact b34 h2
  obtain ⟨g1, r1⟩ := lcr_fma m fv f5 f4 hv1 (ge w5 b5) (ge w4 b4) (by norm_num)
  obtain ⟨g2, r2⟩ := lcr_fma m fv f3 f2 hv1 (ge w3 b3) (ge w2 b2) (by norm_num)
  obtain ⟨g4, r4⟩ := lcr_fma m fv f1 f0 hv1 (ge w1 b1) (ge w0 b0) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  set t1 := ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4) m with ht1d
  set t2 := ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2) m with ht2d
  set t4 := ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0) m with ht4d
  have small : ∀ {x : Binary64} {p q : ℝ}, RndM (val x) (val v * p + q) → |p| ≤ B → |q| ≤ B →
      |val x| ≤ 2 := by
    intro x p q r hp hq
    have h1 : |val v * p + q| ≤ 1 * B + B := by
      have := abs_add_le (val v * p) q
      rw [abs_mul] at this
      have := mul_le_mul hv1 hp (abs_nonneg _) zero_le_one
      linarith only [‹|val v * p + q| ≤ |val v| * |p| + |q|›, this, hq]
    have := (r.abs_le h1).2
    linarith only [this, hB1]
  have bt1 := small r1 b5 b4
  have bt2 := small r2 b3 b2
  have bt4 := small r4 b1 b0
  obtain ⟨g3, r3⟩ := lcr_fma m fv2 g1 g2 hv2 bt1 bt2 (by norm_num)
  set t3 := ExecFloat.Binary.fma v2 t1 t2 m with ht3d
  have bt3 : |val t3| ≤ 8 := by
    have h1 : |val v2 * val t1 + val t2| ≤ 1 * 2 + 2 := by
      have := abs_add_le (val v2 * val t1) (val t2)
      rw [abs_mul] at this
      have := mul_le_mul hv2 bt1 (abs_nonneg _) zero_le_one
      linarith only [‹|val v2 * val t1 + val t2| ≤ |val v2| * |val t1| + |val t2|›, this, bt2]
    have := (r3.abs_le h1).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := lcr_fma m fv2 g3 g4 hv2 bt3 bt4 (by norm_num)
  set q := ExecFloat.Binary.fma v2 t3 t4 m with hqd
  obtain ⟨hqQ, hq, -⟩ := lf_quintM hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5
  have hq1 : |val q| ≤ 1 := hq.trans (by linarith only [hB1])
  obtain ⟨fl, rl⟩ := lcr_fma m fv2 g5 fl0 hv2 hq1 bl0 (by norm_num)
  set l := ExecFloat.Binary.fma v2 q l0 m with hld
  have eL : lcrL m P v s t a = l := rfl
  -- the sum
  obtain ⟨c1, c2⟩ := lf_sumM (M := |st|) (h := val h) (st := st) (le_trans (by norm_num) hB0)
    hB1 hW0 rfl hM0 rv2 hqQ
    hq hG
    rh re1 ha hY rl0 rl
  -- the width
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  have hab : |val (lfAbs h)| ≤ 1102 := by rw [vab, abs_abs]; exact hH
  have h69 : |val (d64 lcrW69)| ≤ 1 / 2 ^ 69 := by rw [w69, abs_of_nonneg (by positivity)]
  obtain ⟨fw, rw'⟩ := lcr_mul m fab f69 (by
    rw [abs_mul]
    have := mul_le_mul hab h69 (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  rw [vab, w69] at rw'
  set w := ExecFloat.Binary.mul (lfAbs h) (d64 lcrW69) m with hwd
  have bw : |val w| ≤ 1 := by
    have h1 : |(|val h|) * (1 / 2 ^ 69)| ≤ 1102 * (1 / 2 ^ 69) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hH (by positivity)
    have := (rw'.abs_le h1).2
    exact this.trans (by norm_num)
  have hM1 : |st| ≤ 2 ^ 11 := hst1.trans (by norm_num)
  have hBW : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (1 / 2 ^ 14) :=
    mul_le_mul hB1 hW1 hW0 (by norm_num)
  have bl : |val l| ≤ 1 := by linarith only [c2, hBW, hM1]
  -- the size of `Y`
  have hM900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 61 := by
    rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hh2 := (rh.abs_le (le_refl |val s + val t|)).1
  rw [← hst] at hh2
  have hφB : (φ : ℝ) ≤ 16 := by linarith only [hc, hB0, hc1]
  have hBM : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (|st| / 16) :=
    mul_le_mul hB1 (hvM.trans (by linarith only [abs_nonneg st])) hW0 (by norm_num)
  have hφM : (83 / 10 * (B : ℝ) + φ) * (val v * val v) ≤ 23 * (|st| / 16) :=
    mul_le_mul (by linarith only [hB1, hφB]) (hvM.trans (by linarith only [abs_nonneg st]))
      hW0 (by norm_num)
  have hφM' : (83 / 10 * (B : ℝ) + φ) / 2 ^ 53 * (val v * val v) ≤ |st| / 2 ^ 48 := by
    linarith only [hφM, abs_nonneg st]
  have hδb : |val h + val l - Y| ≤ |st| / 2 ^ 40 := by
    linarith only [c1, hφM', abs_nonneg st]
  have hYlo : |st| / 2 ≤ |Y| := by
    have a1 := abs_sub_abs_le_abs_sub (val h + val l) Y
    have a2 := abs_sub_abs_le_abs_sub st (val h)
    rw [abs_sub_comm] at a2
    have a3 := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a3
    linarith only [a1, a2, a3, hh2, hδb, c2, hBM, hM0]
  have hY1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Y| := by
    refine hM900.trans (le_trans ?_ hYlo)
    linarith only [hM0]
  have hY2 : |Y| ≤ 2 ^ (900 : ℤ) := by
    have h1 : |Y| ≤ 2 ^ 13 := by
      have a1 := abs_sub_abs_le_abs_sub Y (val h + val l)
      rw [abs_sub_comm] at a1
      have a2 := abs_add_le (val h) (val l)
      linarith only [a1, a2, hH, bl, hδb, hM1]
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨fun hcE => ?_, fun hm ω hω ω0 hB => ?_⟩
  · obtain ⟨fE, wE⟩ := of_decodes hcE
    push_cast at wE
    have hcE0 : 0 ≤ (cE : ℝ) := by linarith only [hc, hB0, hφ]
    have bE : |val (d64 cE2)| ≤ 1 := by
      rw [wE, abs_of_nonneg (by positivity)]
      linarith only [hc1]
    obtain ⟨fe, re⟩ := lcr_fma m fv2 fE fw hv2 bE bw (by norm_num)
    rw [wE] at re
    set e := ExecFloat.Binary.fma v2 (d64 cE2) w m with hed
    have eE : lcrE m cE2 v h = e := rfl
    obtain ⟨e0, e1', em, g1, g2⟩ := lf_widthM (δ := |val h + val l - Y|) (le_trans (by norm_num) hB0) hφ hc hc1 hW0 hW1 rfl hM0 hM1 rv2 rh rw' re c1 c2
    exact ⟨fh, fl, fe, e0, e1', bl, hH.trans (by norm_num), em, hY1, hY2, rh, c1, c2, g1, g2⟩
  show Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - Y| ≤ ulp Y
  have hM0' := abs_nonneg st
  have hBWM : (B : ℝ) * (val v * val v) ≤ 3 / 4 * (|st| / 24) :=
    mul_le_mul hB1 hvM hW0 (by norm_num)
  have hφW : (83 / 10 * (B : ℝ) + φ) * (val v * val v) ≤ 10 * (|st| / 24) := by
    have h1 := mul_le_mul_of_nonneg_left hω
      (show 0 ≤ 83 / 10 * (B : ℝ) + φ by linarith only [hB0, hφ])
    have h2 := mul_le_mul_of_nonneg_right hB hM0'
    have e : (83 / 10 * (B : ℝ) + φ) * (|st| / ω) = (83 / 10 * (B : ℝ) + φ) / ω * |st| := by ring
    rw [e] at h1
    linarith only [h1, h2]
  have hδf : |val h + val l - Y| ≤ 44 / 100 / 2 ^ 53 * |st| := by
    linarith only [c1, hφW, hM0']
  have hlM : |val l| ≤ 4 / 100 * |st| := by linarith only [c2, hBWM, hM0']
  have hhlo : 99 / 100 * |st| ≤ |val h| := by
    have a2 := abs_sub_abs_le_abs_sub st (val h)
    rw [abs_sub_comm] at a2
    linarith only [a2, hh2, hM0]
  have hYlo' : 9 / 10 * |st| ≤ |Y| := by
    have a1 := abs_sub_abs_le_abs_sub (val h + val l) Y
    have a3 := abs_sub_abs_le_abs_sub (val h) (-val l)
    rw [abs_neg, sub_neg_eq_add] at a3
    linarith only [a1, a3, hδf, hlM, hhlo, hM0']
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 62 := by
    rw [show (1 : ℝ) / 2 ^ 62 = 2 ^ (-62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1000' : (2 : ℝ) ^ 13 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine fixDD_faithful hm fh fl (h1000.trans ?_) (hH.trans (le_trans (by norm_num) h1000'))
    ?_ (h1000.trans ?_) ?_
  · linarith only [hhlo, hM0]
  · linarith only [hlM, hhlo, hM0']
  · linarith only [hYlo', hM0]
  · refine hδf.trans ?_
    linarith only [hYlo', hM0']

/-- **The kernel and the test**: NaN or `Y` rounded in the mode. -/
theorem lcrEnd_spec (m : Mode) {P : LFWords} {L : ℝ} {B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P (lfG L) 0 B φ cE p0 p1 p2 p3 p4 p5) {cE2 : Nat}
    {v s t a : Binary64} {Y : ℝ} (F : LCRFront L v s t a Y) :
    (decodes cE2 (2 * cE / 2 ^ 53) = true →
      lcrEnd m P cE2 v s t a = altNaN64 ∨ IsRound m Y (lcrEnd m P cE2 v s t a)) ∧
      (m = .down ∨ m = .up ∨ m = .towardZero → 83 / 10 * (B : ℝ) + φ ≤ 10 →
        Fin64 (fixDD m (lcrH m s t) (lcrL m P v s t a)) ∧
          |val (fixDD m (lcrH m s t) (lcrL m P v s t a)) - Y| ≤ ulp Y) := by
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hφ⟩, -⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hφ := cast hφ; replace hc1 := cast hc1; replace hc := cast hc
  push_cast at hφ hc1 hc
  obtain ⟨k1, k2⟩ := lcrEnd_gen m hP (cE2 := cE2) hφ hc1 (by simpa using hc) F.pre
    (hP.poly (val v) F.hv) F.hY
  exact ⟨fun h => (k1 h).test, fun hm hB => k2 hm 24 F.hvM (by norm_num)
    (div_le_div_of_nonneg_right hB (by norm_num))⟩

end Mathri.Log
