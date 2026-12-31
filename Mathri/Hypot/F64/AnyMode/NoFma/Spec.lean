/-
The programs of `Mathri.Hypot.F64.AnyMode.NoFma.Fn` in the directed modes, of finite inputs: `anFNf` is NaN
or faithful (`anFNf_spec`), `anCRNf` is NaN or the norm rounded in the mode (`anCRNf_spec`), and `quickF` is
NaN or within `2^13` ulp (`quickF_spec`).
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.Fn
public import Mathri.Hypot.Spec
import Mathri.Hypot.F64.AnyMode.NoFma.Kernel
public import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.F64.Mode
import Mathri.F64.ModeSqrt
import Mathri.F64.Err
import Mathri.F64.ModeEnds
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- A faithful point result or a request to use the fallback. -/
theorem anFNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    PointOK 0 x y (anFNf m x y) := by
  apply pointG_spec le_rfl
  rw [zpow_zero, one_mul]
  exact anG_fix_spec anKerNf anKerNf_near hm x y

/-- What the test without an FMA needs, from the bounds of a kernel. -/
theorem nearDD_of {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (s1 : 1 / 2 ^ 400 ≤ v)
    (s2 : v ≤ 2 ^ 501) (k1 : |val h + val l - v| ≤ 1 / 2 ^ 70 * v)
    (k2 : |val l| ≤ 1 / 2 ^ 40 * v) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) h l v (64 / 2 ^ 69) (1 / 2 ^ 70) := by
  have wE : Fin64 (ExecFloat.Binary.ofNatBits wAnE : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wAnE : Binary64) = 64 / 2 ^ 69 := by
    have := of_decodes (w := wAnE) (q := 64 / 2 ^ 69) (by decide +kernel)
    push_cast at this; exact this
  have P0 : 0 < v := lt_of_lt_of_le (by positivity) s1
  have e900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 400 := by
    rw [show (1 : ℝ) / 2 ^ 400 = 2 ^ (-400 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h900 : (2 : ℝ) ^ 501 ≤ 2 ^ (900 : ℤ) := by
    rw [show (2 : ℝ) ^ (900 : ℤ) = 2 ^ 900 from zpow_natCast 2 900]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact
    { fh := fh, fl := fl, fE := wE.1, hE := wE.2, he1 := by norm_num, hB0 := by norm_num,
      hBe := by norm_num, hv := by rw [abs_of_pos P0]; exact k1,
      hl := by rw [abs_of_pos P0]; exact k2.trans (mul_le_mul_of_nonneg_right (by norm_num) P0.le),
      h1 := by rw [abs_of_pos P0]; exact e900.trans s1,
      h2 := by rw [abs_of_pos P0]; exact s2.trans h900 }

/-- **`anCRNf` in a directed mode**: NaN, or the norm rounded in the mode, on finite inputs. -/
theorem anCRNf_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x y : Binary64) :
    ExecFloat.Binary.isNaN (anCRNf m x y) = true ∨
      Fin64 x ∧ Fin64 y ∧ IsRound m (Hypot.norm (val x) (val y)) (anCRNf m x y) :=
  anG_test_spec _ (fun m _ _ _ fh fl s1 s2 k1 k2 => zivDDN_spec m (nearDD_of fh fl s1 s2 k1 k2))
    anKerNf anKerNf_near hm x y

private theorem rnd (m : Mode) {z B : ℝ} (hz : |z| ≤ B) :
    |Model.roundAt fmt z m - z| ≤ B / 2 ^ 52 + 2 * η :=
  (roundAtM_err m z).trans (by
    have : 2 * u * |z| ≤ B / 2 ^ 52 := by
      rw [show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num]
      linarith only [hz]
    linarith only [this])

/-- `√(A² + B²)`, within `2^-41`. -/
theorem quickKer_near (m : Mode) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (ha0 : 1 / 2 ^ 400 ≤ val A) (ha1 : val A ≤ 2 ^ 500) (hb0 : val A / 2 ^ 29 ≤ val B)
    (hb1 : val B ≤ val A) :
    Fin64 (quickKer m A B).1 ∧ Fin64 (quickKer m A B).2 ∧
      |val (quickKer m A B).1 + val (quickKer m A B).2 - Real.sqrt (val A ^ 2 + val B ^ 2)| ≤
        1 / 2 ^ 41 * Real.sqrt (val A ^ 2 + val B ^ 2) ∧
      |val (quickKer m A B).2| ≤ 0 * Real.sqrt (val A ^ 2 + val B ^ 2) := by
  set a := val A with haA
  set b := val B with hbB
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have b0 : 0 ≤ b := le_trans (by positivity) hb0
  set S := a ^ 2 + b ^ 2 with hSd
  have haS : a * a ≤ S := by rw [hSd, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hbb : b * b ≤ a * a := mul_le_mul hb1 hb1 b0 a0.le
  have hS0 : 1 / 2 ^ 800 ≤ S := by
    have := mul_le_mul ha0 ha0 (by positivity) a0.le
    rw [show (1 : ℝ) / 2 ^ 400 * (1 / 2 ^ 400) = 1 / 2 ^ 800 by
      rw [div_mul_div_comm, ← pow_add, one_mul]] at this
    exact this.trans haS
  have hS1 : S ≤ 2 ^ 1001 := by
    have h1 := mul_le_mul ha1 ha1 a0.le (by positivity)
    have h2 : S ≤ 2 * (a * a) := by rw [hSd, sq, sq]; linarith only [hbb]
    have e : (2 : ℝ) ^ 1001 = 2 * (2 ^ 500 * 2 ^ 500) := by rw [← pow_add, ← pow_succ']
    rw [e]; exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have big : (2 : ℝ) ^ 1001 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add,
      show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 from zpow_natCast 2 1023]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have cap : ∀ z : ℝ, |z| ≤ 8 * S → |z| ≤ 2 ^ (1023 : ℤ) := fun z hz =>
    hz.trans (by linarith only [hS1, big])
  have hη : 2 * η ≤ S / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 800 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hS0 (by positivity))
  have haa : |a * a| ≤ S := by rw [abs_of_nonneg (mul_self_nonneg a)]; exact haS
  have hbbS : |b * b| ≤ S := by rw [abs_of_nonneg (mul_self_nonneg b)]; exact hbb.trans haS
  obtain ⟨fp, vp⟩ := mulM_spec m fA fA (by
    rw [← haA]; exact cap _ (haa.trans (by linarith only [Sp])))
  obtain ⟨fq, vq⟩ := mulM_spec m fB fB (by
    rw [← hbB]; exact cap _ (hbbS.trans (by linarith only [Sp])))
  rw [← haA] at vp
  rw [← hbB] at vq
  have ep := rnd m haa
  have eq' := rnd m hbbS
  rw [← vp] at ep
  rw [← vq] at eq'
  unfold quickKer
  dsimp only
  set p := ExecFloat.Binary.mul A A m with hpd
  set q := ExecFloat.Binary.mul B B m with hqd
  clear_value p q
  have p0 : 0 ≤ val p := by
    have := Model.roundAt_mono fmt (mul_self_nonneg a) m
    rwa [Model.roundAt_zero fmt m, ← vp] at this
  have q0 : 0 ≤ val q := by
    have := Model.roundAt_mono fmt (mul_self_nonneg b) m
    rwa [Model.roundAt_zero fmt m, ← vq] at this
  have hsq : a * a + b * b = S := by rw [hSd]; ring
  have hpq : |val p + val q - S| ≤ 3 / 2 ^ 52 * S := by
    have e : val p + val q - S = (val p - a * a) + (val q - b * b) := by rw [← hsq]; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [ep, eq', hη, Sp])
  have hpqa : |val p + val q| ≤ 2 * S := by
    have h := abs_sub_abs_le_abs_sub (val p + val q) S
    rw [abs_of_pos Sp] at h
    linarith only [h, hpq, Sp]
  obtain ⟨fs, vs⟩ := addM_spec m fp fq (cap _ (hpqa.trans (by linarith only [Sp])))
  have es := rnd m hpqa
  rw [← vs] at es
  set s := ExecFloat.Binary.add p q m with hsd
  clear_value s
  have hsS : |val s - S| ≤ 8 / 2 ^ 52 * S := by
    have := abs_sub_le (val s) (val p + val q) S
    linarith only [this, es, hpq, hη, Sp]
  have s0 : 0 ≤ val s := by
    have := (abs_le.1 hsS).1
    linarith only [this, Sp]
  set y := Real.sqrt S with hyd
  have y0 : 0 < y := Real.sqrt_pos.2 Sp
  have yy : y ^ 2 = S := Real.sq_sqrt Sp.le
  have hy400 : 1 / 2 ^ 400 ≤ y := by
    have : (1 / 2 ^ 400 : ℝ) ^ 2 ≤ S := by
      rw [div_pow, one_pow, ← pow_mul]; exact hS0
    exact Real.le_sqrt_of_sq_le this
  have hy501 : y ≤ 2 ^ 501 := by
    rw [hyd, Real.sqrt_le_left (by positivity), ← pow_mul]
    exact hS1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hηy : 2 * η ≤ y / 2 ^ 200 := by
    have : 2 * η ≤ 1 / 2 ^ 400 / 2 ^ 200 := by unfold η; norm_num
    exact this.trans (div_le_div_of_nonneg_right hy400 (by positivity))
  have hrs : |Real.sqrt (val s) - y| ≤ 8 / 2 ^ 52 * y := by
    have h1 : (Real.sqrt (val s) - y) * (Real.sqrt (val s) + y) = val s - S := by
      linear_combination Real.sq_sqrt s0 - yy
    have h2 : |Real.sqrt (val s) - y| * y ≤ |val s - S| := by
      rw [← h1, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) y0.le)]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_right (h2.trans (hsS.trans (le_of_eq ?_))) y0
    rw [← yy]; ring
  have hrsabs : |Real.sqrt (val s)| ≤ 2 * y := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [(abs_le.1 hrs).2, y0]
  obtain ⟨fh, vh⟩ := sqrtM_spec m fs s0
  have eh := rnd m hrsabs
  rw [← vh] at eh
  set h := ExecFloat.Binary.sqrt s m with hhd
  clear_value h y
  have hhy : |val h - y| ≤ 1 / 2 ^ 41 * y := by
    have := abs_sub_le (val h) (Real.sqrt (val s)) y
    linarith only [this, eh, hrs, hηy, y0]
  have z0 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    push_cast at this; exact this
  refine ⟨fh, z0.1, ?_, ?_⟩
  · rw [z0.2, add_zero]; exact hhy
  · rw [z0.2, abs_zero, zero_mul]

/-- Dropping the trailing 52 bits of a magnitude gives the scale word. -/
private theorem quickScale_bits {w : BitVec 64} (hw : w.toNat < 2045 * 2 ^ 52) :
    (quickScale w).toNat = w.toNat / 2 ^ 52 * 2 ^ 52 := by
  rw [quickScale, BitVec.toNat_and, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
  have hi : (w.toNat &&& 2047 * 2 ^ 52) >>> 52 = w.toNat / 2 ^ 52 := by
    rw [Nat.shiftRight_and_distrib, show (2047 * 2 ^ 52 : ℕ) >>> 52 = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have lo : (w.toNat &&& 2047 * 2 ^ 52) % 2 ^ 52 = 0 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
      show (2047 * 2 ^ 52 : ℕ) &&& (2 ^ 52 - 1) = 0 from rfl, Nat.and_zero]
  rw [Nat.shiftRight_eq_div_pow] at hi
  omega

/-- Both words are normal before and after removing the larger exponent. -/
private theorem quickNorm_spec {w s : BitVec 64} {k : ℕ}
    (hk : 61 ≤ k) (hk' : k < 2045) (hs : s.toNat = k * 2 ^ 52)
    (h0 : k * 2 ^ 52 ≤ w.toNat + 28 * 2 ^ 52) (h1 : w.toNat < (k + 1) * 2 ^ 52) :
    Fin64 (quickNorm w s) ∧ val (quickNorm w s) = wordVal w.toNat * 2 ^ (1023 - (k : ℤ)) := by
  let u := w + (0x3ff0000000000000#64 - s)
  have hu : u.toNat = w.toNat + 1023 * 2 ^ 52 - k * 2 ^ 52 := by
    unfold u
    rw [BitVec.toNat_add, BitVec.toNat_sub, hs,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    omega
  obtain ⟨f, v, -⟩ := word_val (w := u) (by omega)
  refine ⟨f, v.trans ?_⟩
  have mod : u.toNat % 2 ^ 52 = w.toNat % 2 ^ 52 := by omega
  have exp : ((u.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075 =
      ((w.toNat / 2 ^ 52 : ℕ) : ℤ) - 1075 + (1023 - (k : ℤ)) := by omega
  rw [wordVal, ite_eq_right (by omega), wordVal, ite_eq_right (by omega),
    wordAbs, wordAbs, mod, exp, zpow_add₀ (by norm_num), mul_assoc]

private theorem quickScale_val {s : BitVec 64} {k : ℕ} (hk : 61 ≤ k) (hk' : k < 2045)
    (hs : s.toNat = k * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits s.toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits s.toNat) = 2 ^ (-(1023 - (k : ℤ))) := by
  obtain ⟨f, v, -⟩ := word_val (w := s) (by omega)
  refine ⟨f, v.trans ?_⟩
  rw [wordVal, ite_eq_right (by omega), wordAbs, hs, Nat.mul_mod_left, Nat.add_zero,
    Nat.mul_div_cancel _ (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ (by norm_num)]
  congr 1
  omega

/-- The point shortcut for p45 and p49 works in every rounding mode. -/
theorem quickF_spec (m : Mode) (x y : Binary64) : PointOK 13 x y (quickF m x y) := by
  unfold quickF
  dsimp only
  split_ifs with gap good
  · exact pointFar_spec (by decide) gap
  swap
  · exact .inl (by decide +kernel)
  obtain ⟨h1, h2, h3, fx, fy, -⟩ := words good
  obtain ⟨lo, hi, N2, hN, AN, NA, hAB⟩ := near_bounds good gap
  set a := anHi x y
  set b := anLo x y
  set A := wordVal a.toNat
  set B := wordVal b.toNat
  set N := Hypot.norm (val x) (val y)
  set s := quickScale a
  let k := a.toNat / 2 ^ 52
  let n : ℤ := 1023 - (k : ℤ)
  have k0 : 61 ≤ k := by unfold k; omega
  have k1 : k < 2045 := by unfold k; omega
  have hs : s.toNat = k * 2 ^ 52 := quickScale_bits h2
  rw [show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl,
    BitVec.toNat_sub_of_le (BitVec.le_def.2 h3)] at gap
  have ak : k * 2 ^ 52 ≤ a.toNat ∧ a.toNat < (k + 1) * 2 ^ 52 := by
    clear * - a k
    unfold k
    omega
  have bk : k * 2 ^ 52 ≤ b.toNat + 28 * 2 ^ 52 := by
    clear * - gap ak
    omega
  obtain ⟨fk, vk⟩ := quickScale_val k0 k1 hs
  obtain ⟨fa, va⟩ := quickNorm_spec (w := a) k0 k1 hs (ak.1.trans (Nat.le_add_right _ _)) ak.2
  obtain ⟨fb, vb⟩ := quickNorm_spec (w := b) k0 k1 hs bk (h3.trans_lt ak.2)
  have pn := two_zpow_pos n
  have a0 : 1 ≤ A * 2 ^ n := by
    have h := wordVal_le (a := s.toNat) (c := a.toNat) (hs.le.trans ak.1)
    obtain ⟨-, v, -⟩ := word_val (w := s) (by omega)
    rw [← v, vk] at h
    rw [show (2 : ℝ) ^ (-n) = (2 ^ n)⁻¹ by rw [zpow_neg]] at h
    exact (inv_le_iff_one_le_mul₀ pn).1 h
  have a1 : A * 2 ^ n ≤ 2 ^ 500 := by
    obtain ⟨f, v, t⟩ := word_val (w := a) (by omega)
    have c := abs_lt_of_word f (T := k + 1) (by omega) (by rw [t]; clear * - ak; omega)
    rw [v, abs_of_nonneg (wordVal_nn _)] at c
    refine (mul_le_mul_of_nonneg_right c.le pn.le).trans ?_
    rw [← zpow_add₀ (by norm_num), show ((↑(k + 1) : ℤ) - 1023 + n) = 1 by unfold n; omega]
    norm_num
  have s0 : (1 : ℝ) / 2 ^ 400 ≤ A * 2 ^ n := le_trans (by norm_num) a0
  have BA : B ≤ A := wordVal_le h3
  have Bn := mul_le_mul_of_nonneg_right BA pn.le
  obtain ⟨fh, -, e1, e2⟩ := quickKer_near m fa fb (by rw [va]; exact s0) (by rw [va]; exact a1)
    (by rw [va, vb]; exact le_trans (le_of_eq (div_mul_eq_mul_div _ _ _).symm)
          (mul_le_mul_of_nonneg_right hAB pn.le))
    (by rw [va, vb]; exact Bn)
  have eN : Real.sqrt (val (quickNorm a s) ^ 2 + val (quickNorm b s) ^ 2) = N * 2 ^ n := by
    rw [va, vb]
    change Real.sqrt ((A * 2 ^ n) ^ 2 + (B * 2 ^ n) ^ 2) = _
    rw [show (A * 2 ^ n) ^ 2 + (B * 2 ^ n) ^ 2 = (N * 2 ^ n) ^ 2 by
      rw [mul_pow N, N2]; ring, Real.sqrt_sq (mul_nonneg hN pn.le)]
  rw [eN] at e1 e2
  set h := (quickKer m (quickNorm a s) (quickNorm b s)).1
  set l := (quickKer m (quickNorm a s) (quickNorm b s)).2
  set ki : Binary64 := ExecFloat.Binary.ofNatBits s.toNat
  have N0 := lo.trans AN
  have N1 := NA.trans (mul_le_mul_of_nonneg_left hi.le (by norm_num))
  have s1 := s0.trans (mul_le_mul_of_nonneg_right AN pn.le)
  have Np : 0 < N := (two_zpow_pos _).trans_le N0
  have hu : N ≤ 2 ^ 53 * ulp N := by
    have := ulp_ge N
    rw [abs_of_pos Np, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
    linarith only [this]
  refine .inr (.inr ⟨fx, fy, Np, ?_⟩)
  have P0 : 0 < N * 2 ^ n := mul_pos Np pn
  -- `h` alone is near: `h + l` is, and the ending takes `h`
  have hh : |val h - N * 2 ^ n| ≤ 1 / 2 ^ 41 * (N * 2 ^ n) + |val l| := by
    have := abs_sub_le (val h) (val h + val l) (N * 2 ^ n)
    rw [show val h - (val h + val l) = -val l by ring, abs_neg] at this
    linarith only [this, e1]
  have hh' : |val h - N * 2 ^ n| ≤ 1 / 2 ^ 40 * (N * 2 ^ n) := by linarith only [hh, e2, P0]
  have un := unscale (m := m) fh fk vk N0 N1 s1 hh'
  refine ⟨un.1, ?_⟩
  have pn' := two_zpow_pos (-n)
  have eN : N * 2 ^ n * 2 ^ (-n) = N := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have e : val (ExecFloat.Binary.mul h ki m) - N = (val h - N * 2 ^ n) * 2 ^ (-n) := by
    rw [un.2, sub_mul, eN]
  rw [e, abs_mul, abs_of_pos pn']
  have := mul_le_mul_of_nonneg_right hh' pn'.le
  rw [mul_assoc (1 / 2 ^ 40 : ℝ), eN] at this
  refine this.trans ?_
  have h0 : 0 ≤ ulp N := le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
  rw [show (2 : ℝ) ^ (13 : ℤ) = 2 ^ 13 by norm_num]
  linarith only [hu, h0]

end Mathri.Hypot.F64.AnyMode.NoFma
