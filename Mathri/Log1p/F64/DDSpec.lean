/-
The programs of `Mathri.Log1p.F64.DDFn` on their domain, against `log(1 + x)/L` for the base's `L`
(`LpInst`: the tables, the polynomial and the test's constant of an instance):

* `lpCr_spec`: the rounding test gives `RN`, if the slow path does;
* `lpP0_spec`: `h + l` is faithful;
* `lpIn_spec`: the neighbour test encloses strictly, if the slow path does.

`lpDom_spec` says what the test on the word of `x` means, and `lpDom_off` that it fails on the special
inputs: there the slow path's promise is the program's.
-/
module

public import Mathri.Log1p.F64.DDFn
public import Mathri.Log1p.F64.DDTiny
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An instance: base `L` (`e` for base `e`), the words `P`, a domain from the word `lo`, whose value is
at least `2^-26` in base `e` and `2^-23` in another. -/
structure LpInst (e : Bool) (P : LFWords) (L : ℝ) (lo : BitVec 64) : Prop where
  base : e = true → L = 1
  lo_le : (if e then 0x3e50000000000000 else 0x3e80000000000000) ≤ lo.toNat
  lo_lt : lo.toNat < 0x7fa0000000000000
  inst : ∃ Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
    LFInst P L Llo Lhi ch cl c0h c0l ∧ LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧
      κ ≤ 13 / 4 ∧ (101 / 100 : ℝ) ≤ κ * L ∧ (cE : ℝ) * L ≤ 7 ∧ |(c0l : ℝ)| * L ≤ 1 / 2 ^ 55

/-- The tiny inputs of an instance, from its tables and its polynomial. -/
theorem tinyOK_of {e : Bool} {P : LFWords} {L : ℝ} (hb : e = true → L = 1) {Llo Lhi ch cl c0h c0l : ℚ}
    (hT : LFInst P L Llo Lhi ch cl c0h c0l) (hcl : |(c0l : ℝ)| * L ≤ 1 / 2 ^ 55) {p0 : ℚ}
    (hd : decodes P.p0 p0 = true) (hp : |(p0 : ℝ)| ≤ 1)
    (hG : ∀ v : ℝ, |v| ≤ 1 / 2 ^ 30 → |v * v * p0 - lfG L v| ≤ 1 / 2 ^ 29 * (v * v)) : TinyOK e P L := by
  obtain ⟨hL1, hL2, -, -, -, -, -, hc, hcl2, hc0, hc1⟩ := lfBase_spec hT.base hT.hL
  have hdec := hT.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fc, vc⟩ := of_decodes hdec.1.2
  obtain ⟨fl, vl⟩ := of_decodes hdec.2
  obtain ⟨fp, vp⟩ := of_decodes hd
  refine ⟨hb, hL1, hL2, fun _ => ⟨c0h, fc, vc, by linarith only [hc0], hc1, ?_⟩,
    ⟨fc, fl, by rw [show val (d64 P.c0h) = c0h from vc]; exact hc0,
      by rw [show val (d64 P.c0h) = c0h from vc]; exact hc1, by rw [show val (d64 P.c0l) = c0l from vl]; exact hcl2,
      by rw [show val (d64 P.c0h) = c0h from vc, show val (d64 P.c0l) = c0l from vl]; exact hc⟩, fp, ?_, fun v hv => ?_⟩
  · rw [show (c0h : ℝ) * L - 1 = ((c0h : ℝ) + c0l) * L - 1 - c0l * L by ring]
    have := abs_sub (((c0h : ℝ) + c0l) * L - 1) (c0l * L)
    rw [abs_mul (c0l : ℝ), abs_of_pos (by linarith only [hL1] : 0 < L)] at this
    linarith only [this, hc, hcl]
  · rw [show val (d64 P.p0) = p0 from vp]; exact hp
  · rw [show val (d64 P.p0) = p0 from vp]; exact hG v hv

/-- `p0` alone in place of a polynomial with coefficients at most `1`. -/
theorem p0_alone {L φ p0 p1 p2 p3 p4 p5 v : ℝ} (h1 : |p1| ≤ 1) (h2 : |p2| ≤ 1) (h3 : |p3| ≤ 1)
    (h4 : |p4| ≤ 1) (h5 : |p5| ≤ 1) (hv : |v| ≤ 1 / 2 ^ 30) (hφ : φ ≤ 2 ^ 22)
    (h : |v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG L v| ≤ φ / 2 ^ 53 * (v * v)) :
    |v * v * p0 - lfG L v| ≤ 1 / 2 ^ 29 * (v * v) := by
  have hv1 : |v| ≤ 1 := hv.trans (by norm_num)
  have m : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 2 → |v * a + b| ≤ 3 := fun {a b} ha hb => by
    have t := abs_add_le (v * a) b
    have p := mul_le_mul hv1 ha (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at p
    exact t.trans (by linarith only [p, hb])
  have w0 : 0 ≤ v * v := mul_self_nonneg v
  have hvv : v * v ≤ 1 / 2 ^ 30 * |v| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have a0 := abs_nonneg v
  have hr : |quintR p0 p1 p2 p3 p4 p5 v - p0| ≤ 3 / 2 * |v| := by
    have e : quintR p0 p1 p2 p3 p4 p5 v - p0 =
        v * p1 + v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)) := by unfold quintR; ring
    rw [e]
    have t := abs_add_le (v * p1) (v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)))
    have k1 := m h5 (h4.trans (by norm_num))
    have k2 := m h3 (h2.trans (by norm_num))
    have k3 : |v * v * (v * p5 + p4) + (v * p3 + p2)| ≤ 6 := by
      have t := abs_add_le (v * v * (v * p5 + p4)) (v * p3 + p2)
      have p : |v * v * (v * p5 + p4)| ≤ 1 * 3 := by
        rw [abs_mul, abs_of_nonneg w0]
        exact mul_le_mul (by linarith only [hvv, hv1]) k1 (abs_nonneg _) (by norm_num)
      linarith only [t, p, k2]
    have k4 : |v * v * (v * v * (v * p5 + p4) + (v * p3 + p2))| ≤ 1 / 2 ^ 30 * |v| * 6 := by
      rw [abs_mul, abs_of_nonneg w0]
      exact mul_le_mul hvv k3 (abs_nonneg _) (by positivity)
    have k5 : |v * p1| ≤ |v| := by
      rw [abs_mul]; have := mul_le_mul_of_nonneg_left h1 a0; linarith only [this]
    linarith only [t, k4, k5, a0]
  have e : v * v * p0 - lfG L v = (v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG L v) -
      v * v * (quintR p0 p1 p2 p3 p4 p5 v - p0) := by ring
  rw [e]
  have t := abs_sub (v * v * quintR p0 p1 p2 p3 p4 p5 v - lfG L v) (v * v * (quintR p0 p1 p2 p3 p4 p5 v - p0))
  rw [abs_mul (v * v), abs_of_nonneg w0] at t
  have k := mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hv (by norm_num))) w0
  have k2 : φ / 2 ^ 53 * (v * v) ≤ 2 ^ 22 / 2 ^ 53 * (v * v) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hφ (by norm_num)) w0
  linarith only [t, h, k, k2, w0]

/-- The tiny inputs of a fast path's polynomial. -/
theorem tinyOK_lf {e : Bool} {P : LFWords} {L : ℝ} (hb : e = true → L = 1) {Llo Lhi ch cl c0h c0l : ℚ}
    (hT : LFInst P L Llo Lhi ch cl c0h c0l) (hcl : |(c0l : ℝ)| * L ≤ 1 / 2 ^ 55)
    {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} (hQ : LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5) : TinyOK e P L := by
  have hd := hQ.dec
  simp only [Bool.and_eq_true] at hd
  have hbd := hQ.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hbd
  have cast : ∀ {x : ℚ}, |x| ≤ B → |(x : ℝ)| ≤ 1 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (h.trans (hB1.trans (by norm_num : (3 : ℚ) / 4 ≤ 1)))
    push_cast at this; exact this
  have hφ1 : (φ : ℝ) ≤ 2 ^ 22 := by
    have : φ ≤ 2 ^ 22 := by linarith only [hc, hc1, hB0, hκ]
    exact_mod_cast this
  exact tinyOK_of hb hT hcl hd.1.1.1.1.1.1 (cast b0) fun v hv =>
    p0_alone (cast b1) (cast b2) (cast b3) (cast b4) (cast b5) hv hφ1 (hQ.poly v (hv.trans (by norm_num)))

theorem LpInst.tiny {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo) :
    TinyOK e P L := by
  obtain ⟨hb, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, hQ, -, -, -, hcl⟩ := hI
  exact tinyOK_lf hb hT hcl hQ

private theorem wa_1019 : wordAbs 0x7fa0000000000000 = 2 ^ (1019 : ℤ) := by
  unfold wordAbs
  rw [show (0x7fa0000000000000 / 2 ^ 52 : ℕ) = 2042 by norm_num,
    show (2 ^ 52 + 0x7fa0000000000000 % 2 ^ 52 : ℕ) = 2 ^ 52 by norm_num, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  norm_num
private theorem wa_26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_23 : wordAbs 0x3e80000000000000 = 1 / 2 ^ 23 := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- What the test on the word says. -/
theorem lpDom_spec {lo : BitVec 64} {x : Binary64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x7fa0000000000000) (h : lpDom lo x) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ |val x| < 2 ^ (1019 : ℤ) ∧ -1 < val x ∧
      (0x3e80000000000000 ≤ lo.toNat → 1 / 2 ^ 23 ≤ |val x|) := by
  obtain ⟨h1, h2⟩ := h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, ha,
    show (0x7fa0000000000000#64).toNat = 0x7fa0000000000000 from rfl] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at h2
  have h3 : lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fa0000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c1019 := word_cmp hf (c := 0x7fa0000000000000) (by norm_num)
  rw [wa_1019] at c1019
  have low : ∀ {c : ℕ} {r : ℝ}, 2 ^ 52 ≤ c → c < 0x7ff0000000000000 → wordAbs c = r →
      c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → r ≤ |val x| := by
    intro c r c1 c2 hr hc
    have k := word_cmp hf (c := c) (by omega)
    rw [hr] at k
    rcases Nat.lt_or_eq_of_le hc with h | h
    · exact (k.2.2 h).le
    · exact (k.2.1 h.symm).ge
  refine ⟨hf, low (by norm_num) (by norm_num) wa_26 (by omega), c1019.1 h3.2, ?_,
    fun hc => low (by norm_num) (by norm_num) wa_23 (by omega)⟩
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have := (sign_word hf (by omega)).1 hs; linarith only [this]
  · have c1 := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wa_1] at c1; exact (abs_lt.1 c1).1

/-- The test fails off `(-1, ∞)`, at `0` and on what is not finite. -/
theorem lpDom_off {lo : BitVec 64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x7fa0000000000000) {x : Binary64}
    (h : ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0)) : ¬ lpDom lo x := by
  intro hd
  obtain ⟨hf, h26, -, h1, -⟩ := lpDom_spec hl0 hl1 hd
  exact h ⟨hf, h1, fun h0 => by rw [h0, abs_zero] at h26; norm_num at h26⟩

/-- The test fails at `-1`. -/
theorem lpDom_m1 (lo : BitVec 64) :
    ¬ lpDom lo (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) :=
  fun h => absurd h.2 (by decide +kernel)

theorem LpInst.lo_le' {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo) :
    0x3e50000000000000 ≤ lo.toNat := by
  have hl := hI.lo_le
  split_ifs at hl <;> omega

/-- **2Sum of `1` and `x`** is exact, up to `2^1020`. -/
private theorem lpOnePlus_spec {x : Binary64} (hx : Fin64 x) (hb : |val x| ≤ 2 ^ (1020 : ℤ)) :
    Fin64 (lpOnePlus x).1 ∧ Fin64 (lpOnePlus x).2 ∧
      val (lpOnePlus x).1 = Model.roundAt fmt (1 + val x) ∧
      val (lpOnePlus x).1 + val (lpOnePlus x).2 = 1 + val x := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hη := η_le
  have hM : (1 : ℝ) ≤ 2 ^ (1020 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have h8 : (2 : ℝ) ^ (1023 : ℤ) = 8 * 2 ^ (1020 : ℤ) := by
    rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  generalize (2 : ℝ) ^ (1020 : ℤ) = M at hb hM h8
  have e : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200 := rn_err
  have b1 := abs_add_le 1 (val x)
  rw [abs_one] at b1
  have fs : Fin64 (d64 wOne64 + x) := add_fin f1 hx (by rw [v1, h8]; linarith only [b1, hb, hM])
  have vs : val (d64 wOne64 + x) = Model.roundAt fmt (1 + val x) := by rw [add_val fs, v1]
  have es := e (1 + val x)
  rw [← vs] at es
  set s := d64 wOne64 + x
  have bs := abs_sub_abs_le_abs_sub (val s) (1 + val x)
  have b2 := abs_sub (val s) 1
  rw [abs_one] at b2
  have fb : Fin64 (s - d64 wOne64) := sub_fin fs f1 (by rw [v1, h8]; linarith only [b2, bs, es, b1, hb, hM])
  have vb : val (s - d64 wOne64) = Model.roundAt fmt (val s - 1) := by rw [sub_val fb, v1]
  have eb := e (val s - 1)
  rw [← vb] at eb
  set bb := s - d64 wOne64
  have b3 := abs_sub_abs_le_abs_sub (val bb) (val s - 1)
  have b4 := abs_sub (val s) (val bb)
  have b5 := abs_sub (val x) (val bb)
  -- `s - bb` is near `1`, `x - bb` small
  have fc : Fin64 (s - bb) := sub_fin fs fb (by rw [h8]; linarith only [b4, b3, eb, b2, bs, es, b1, hb, hM])
  have vc := sub_val fc
  have ec := e (val s - val bb)
  rw [← vc] at ec
  have n1 : |val s - val bb| ≤ 1 + (|val s - 1| / 2 ^ 53 + 1 / 2 ^ 200) := by
    have := abs_add_le 1 (-(val bb - (val s - 1)))
    rw [abs_one, abs_neg, show 1 + -(val bb - (val s - 1)) = val s - val bb by ring] at this
    linarith only [this, eb]
  have b6 := abs_sub_abs_le_abs_sub (val (s - bb)) (val s - val bb)
  have b7 := abs_sub 1 (val (s - bb))
  rw [abs_one] at b7
  have fd : Fin64 (d64 wOne64 - (s - bb)) := sub_fin f1 fc (by
    rw [v1, h8]; linarith only [b7, b6, ec, n1, b2, bs, es, b1, hb, hM])
  have vd := sub_val fd
  rw [v1] at vd
  have ed := e (1 - val (s - bb))
  rw [← vd] at ed
  have fx : Fin64 (x - bb) := sub_fin hx fb (by rw [h8]; linarith only [b5, b3, eb, b2, bs, es, b1, hb, hM])
  have vx := sub_val fx
  have ex := e (val x - val bb)
  rw [← vx] at ex
  have b8 := abs_sub_abs_le_abs_sub (val (d64 wOne64 - (s - bb))) (1 - val (s - bb))
  have b9 := abs_sub_abs_le_abs_sub (val (x - bb)) (val x - val bb)
  have n2 : |val x - val bb| ≤ 1 / 4 * M + 2 := by
    have k := abs_add_le (-(val s - (1 + val x))) (-(val bb - (val s - 1)))
    rw [abs_neg, abs_neg, show -(val s - (1 + val x)) + -(val bb - (val s - 1)) = val x - val bb by ring] at k
    linarith only [k, es, eb, b2, bs, b1, hb, hM]
  have b10 := abs_add_le (val (d64 wOne64 - (s - bb))) (val (x - bb))
  have fT : Fin64 (d64 wOne64 - (s - bb) + (x - bb)) := add_fin fd fx (by
    rw [h8]; linarith only [b10, b8, b9, ed, ex, n2, b7, b6, ec, n1, b2, bs, es, b1, hb, hM])
  have key := twoSum_real (onGrid_val f1) (onGrid_val hx)
  rw [v1] at key
  refine ⟨fs, fT, vs, ?_⟩
  show val s + val (d64 wOne64 - (s - bb) + (x - bb)) = 1 + val x
  rw [add_val fT, vd, vx, vc, vb, vs]
  have := key
  simp only at this
  linarith only [this]

/-- `X + T = 1 + x`, as the kernel asks for them. -/
theorem lpArg {lo : BitVec 64} {x : Binary64} (hl0 : 0x3e50000000000000 ≤ lo.toNat)
    (hl1 : lo.toNat < 0x7fa0000000000000) (hd : lpDom lo x) :
    Fin64 (lpOnePlus x).1 ∧ Fin64 (lpOnePlus x).2 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lpOnePlus x).1 ∧
      val (lpOnePlus x).1 ≤ 2 ^ (1020 : ℤ) ∧
      |val (lpOnePlus x).2| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val (lpOnePlus x).1 ∧
      val (lpOnePlus x).1 + val (lpOnePlus x).2 = 1 + val x := by
  obtain ⟨hf, h26, h53, h1, -⟩ := lpDom_spec hl0 hl1 hd
  obtain ⟨fX, fT, vX, hXT⟩ := lpOnePlus_spec hf (h53.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hm1 := lp_ge_m1 hf h1
  have eX := rn_err (1 + val x)
  rw [← vX, abs_of_pos (by linarith only [h1] : 0 < 1 + val x)] at eX
  have hXlo : 1 / 2 ^ 54 ≤ val (lpOnePlus x).1 := by linarith only [(abs_le.1 eX).1, hm1]
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lpOnePlus x).1 := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -54)
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at h2
    exact h2.trans hXlo
  have k2 : val (lpOnePlus x).1 ≤ 2 ^ (1020 : ℤ) := by
    have hM : (1 : ℝ) ≤ 2 ^ (1019 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    rw [show (1020 : ℤ) = 1 + 1019 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    -- `X ≤ 1 + x + (1 + x)/2^53 + 2^-200`, and `1 + x` is nearly `2^1019` where that matters
    rcases le_total (val x) (2 ^ 60) with h | h
    · have h60 : (2 : ℝ) ^ 62 ≤ 2 ^ (1019 : ℤ) := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith only [(abs_le.1 eX).2, h, h60]
    · linarith only [(abs_le.1 eX).2, (abs_lt.1 h53).2, h]
  have k3 : |val (lpOnePlus x).2| ≤ (101 / 100 : ℝ) / 2 ^ 53 * val (lpOnePlus x).1 := by
    rw [show val (lpOnePlus x).2 = -(val (lpOnePlus x).1 - (1 + val x)) by linarith only [hXT], abs_neg]
    linarith only [eX, hXlo, (abs_le.1 eX).1]
  exact ⟨fX, fT, k1, k2, k3, hXT⟩

/-- **The kernel on `x`**: what the ends ask for. -/
theorem lpPre {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo) {x : Binary64}
    (hd : lpDom lo x) : ∃ κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ,
      LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5 ∧ L ≤ 24 / 10 ∧ (cE : ℝ) * L ≤ 7 ∧
      LFPreF (lfG L) κ (lfV P (lpOnePlus x).1) (lfS P (lpOnePlus x).1) (lpT e P (lpOnePlus x).1)
        (lpA e P (lpOnePlus x).1 (lpOnePlus x).2) (Real.log (1 + val x) / L) ∧
      val (lfV P (lpOnePlus x).1) * val (lfV P (lpOnePlus x).1) ≤
        17 / 1000 * (|val (lfS P (lpOnePlus x).1) + val (lpT e P (lpOnePlus x).1)| * L) := by
  obtain ⟨hb, hl, hl2, Llo, Lhi, ch, cl, c0h, c0l, κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hT, hQ, hκ,
    hκL, hcL, -⟩ := hI
  obtain ⟨hf, h26, h53, h1, h23⟩ := lpDom_spec (by split_ifs at hl <;> omega) hl2 hd
  obtain ⟨fX, fT, k1, k2, k3, hXT⟩ := lpArg (by split_ifs at hl <;> omega) hl2 hd
  have hm1 := lp_ge_m1 hf h1
  have hXp : 0 ≤ val (lpOnePlus x).1 := (two_zpow_pos _).le.trans k1
  obtain ⟨-, hL2, -⟩ := lfBase_spec hT.base hT.hL
  refine ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL2, hcL, ?_⟩
  rw [← hXT]
  cases e
  · have h24 := log1p_abs_ge (by linarith only [hm1]) (by norm_num) (h23 hl) (by norm_num)
    rw [← hXT] at h24
    simp only [lpT, lpA, Bool.false_eq_true, ↓reduceIte]
    exact lfDDg_pre hT (by norm_num) hκL fX fT k1 k2 k3 (by linarith only [h24])
  · have hL := hb rfl
    subst hL
    rw [mul_one] at hκL
    obtain ⟨h27, -⟩ := lp_ell hf hm1 h26
    rw [← hXT] at h27
    simp only [lpT, lpA, ↓reduceIte, div_one]
    obtain ⟨k, r, h⟩ := lfRed_spec hT fX k1
    refine ⟨lfDD_pre hT hκ (by exact_mod_cast (le_trans (by norm_num) hκL : (0 : ℝ) ≤ κ)) fX fT k1 (.inl k2)
      (k3.trans ?_) h27 (by rw [sub_self, abs_zero]; positivity), lfVV h⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hκL]) hXp

/-- **The rounding test**, from a slow path that rounds correctly. -/
theorem lpCr_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x slow : Binary64} (hd : lpDom lo x)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (1 + val x) / L)) :
    Fin64 (lpCr e P x slow) ∧ val (lpCr e P x slow) = Model.roundAt fmt (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, -, -, hp, -⟩ := lpPre hI hd
  exact lfEnd_of (lfOut_pre hQ hp) hs

/-- **`h + l` is faithful.** -/
theorem lpP0_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x : Binary64} (hd : lpDom lo x) : Fin64 ((lpHL e P x).1 + (lpHL e P x).2) ∧
      |val ((lpHL e P x).1 + (lpHL e P x).2) - Real.log (1 + val x) / L| ≤
        ulp (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL, hcL, hp, hvv⟩ := lpPre hI hd
  exact lfHL_p0 hQ hp hL hcL hvv

/-- **The neighbour test**, from a slow path that encloses strictly. -/
theorem lpIn_spec {e : Bool} {P : LFWords} {L : ℝ} {lo : BitVec 64} (hI : LpInst e P L lo)
    {x : Binary64} {slow : Binary64 × Binary64} (hd : lpDom lo x)
    (hs : EnclX slow.1 slow.2 (Real.log (1 + val x) / L)) :
    EnclX (lpIn e P x slow).1 (lpIn e P x slow).2 (Real.log (1 + val x) / L) := by
  obtain ⟨κ, B, φ, cE, p0, p1, p2, p3, p4, p5, hQ, hL, hcL, hp, hvv⟩ := lpPre hI hd
  exact nbrSelS_enclX (fun ht => lfHL_in hQ hp hL hcL hvv ht) hs

end Mathri.Log1p
