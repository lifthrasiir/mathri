/-
The promises of the binary64 `sind`, `cosd` and `tand` programs (`Mathri.Special.Deg.dhFn`), on a kernel of
`sinpi`, `cospi` or `tanpi` (`Mathri.Pi.PPKerOKe`) and a double-double of `y·π/5760`: within `2^p` ulps, with the values of
`Mathri.Special.Deg.Spec` at the zeros and poles (`dhFn_spec`).
-/
module

public import Mathri.Special.Deg.F64.Fn
public import Mathri.Pi.F64.Spec
public import Mathri.Special.Deg.F32.CR.TMD
public import Mathri.Special.Deg.Spec
import Mathri.Special.Deg.F32.Spec
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Deg

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The positive path -/

private theorem ppExact_iff (t : Binary64) (i : BitVec 32) :
    ppExact t i ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ∧ i.toNat % 64 = 0 := by
  unfold ppExact
  rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, show (1#64).toNat = 1 from rfl]
  have h1 : i.toNat % 2 ^ 6 % 2 ^ 64 = i.toNat % 64 := by omega
  have h2 : ExecFloat.Binary.toNatBits t % 2 ^ 64 % 2 ^ 63 = ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    omega
  rw [h1, h2, Nat.lt_one_iff, Nat.or_eq_zero_iff]

private theorem word_zero_iff {t : Binary64} (ht : Fin64 t) :
    ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ↔ val t = 0 := by
  obtain ⟨-, -, s3, s4⟩ := F64.val_word_sign t ht
  exact ⟨s4, fun h => by by_contra h'; exact s3 h' h⟩

/-- **A kernel's promise on the numerator `y`** for `fn`, from the facts `dhRed_spec` gives off the
multiples of 90: a finite result within `2^p` ulps. -/
def DhKtOK (fn : PiFn) (kt : BitVec 32 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {K m : ℤ} {y : Binary64} {A : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 y → |val y| ≤ 45 * (1 / 2 + 1 / 2 ^ 20) → (∃ z : ℤ, val y = z / 2 ^ 107) →
    Real.pi * A = K * Real.pi / 128 + val y * (Real.pi / 5760) + m * (2 * Real.pi) →
    1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| → 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| →
    Fin64 (kt i y) ∧ |val (kt i y) - pifR fn A| ≤ 2 ^ p * ulp (pifR fn A)

/-- **A double-double's promise**: `dd y` is `y·π/5760` within `ε` relative and `δ` absolute, with
the bounds the kernels ask. -/
def DhDDOK (dd : Binary64 → Binary64 × Binary64) (ε δ : ℝ) : Prop :=
  ∀ {y : Binary64}, Fin64 y → |val y| ≤ 45 * (1 / 2 + 1 / 2 ^ 20) → (∃ z : ℤ, val y = z / 2 ^ 107) →
    Fin64 (dd y).1 ∧ Fin64 (dd y).2 ∧ |val (dd y).1| ≤ 1 / 80 ∧
      |val (dd y).2| ≤ 1 / 2 ^ 51 * |val (dd y).1| + 1 / 2 ^ 76 ∧
      (val (dd y).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd y).1|) ∧
      |val (dd y).1 + val (dd y).2 - val y * (Real.pi / 5760)| ≤
        ε * |val y * (Real.pi / 5760)| + δ

theorem dhDD_ok : DhDDOK dhDD (1 / 2 ^ 102) (1 / 2 ^ 128) := fun hy hyb hz => dhDD_spec hy hyb hz

/-- A kernel of `sinpi`, `cospi` or `tanpi` on a double-double keeps its promise on `y`. -/
theorem dhKt_ok {fn : PiFn} {dd : Binary64 → Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε δ : ℝ} (hd : DhDDOK dd ε δ)
    (hk : PPKerOKe fn ker p ε δ) : DhKtOK fn (dhKt dd ker) p := by
  intro i K m y A hidx yf yb yz hX hS hC
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd yf yb yz
  have hrb : |val y * (Real.pi / 5760)| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 5760)]
    have := mul_le_mul_of_nonneg_right yb (by positivity : 0 ≤ Real.pi / 5760)
    linarith only [this, Real.pi_pos]
  exact hk hidx frh frl hh hl hrh0 hrb hred hX hS hC

/-- **The positive path off the multiples of 90** is within `2^p` ulps. -/
private theorem dhPos_acc (fn : PiFn) {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : DhKtOK fn kt p) {a : Binary64} (h : DhIn a) (hn : ∀ n : ℤ, val a ≠ 90 * n) :
    Fin64 (dhPos kt fn a) ∧
      |val (dhPos kt fn a) - pifR fn (val a / 180)| ≤ 2 ^ p * ulp (pifR fn (val a / 180)) := by
  obtain ⟨K, m, hidx, yf, yb, yz, hX⟩ := dhRed_spec h
  have hidx' : ((pfIdx (dgY (dhR a)).2).toNat : ℤ) % 256 = K % 256 := by omega
  have hne : ¬ ppExact (dgY (dhR a)).1 (pfIdx (dgY (dhR a)).2) := by
    rw [ppExact_iff, word_zero_iff yf]; rintro ⟨h0, h64⟩
    obtain ⟨j, hj⟩ : ∃ j, K = 64 * j := ⟨K / 64, by omega⟩
    apply hn (j + 4 * m)
    rw [h0, hj] at hX; push_cast at hX ⊢; linarith only [hX]
  have ep : dhPos kt fn a = kt (pfIdx (dgY (dhR a)).2) (dgY (dhR a)).1 := by
    unfold dhPos; exact ite_eq_right_of_eq_false _ _ (eq_false hne)
  rw [ep]
  have hg := onGrid_val h.fin
  refine hk (m := m) hidx' yf yb yz ?_
    (sin_deg_lower64 hg h.lo (fun n e => hn (2 * n) (by rw [e]; push_cast; ring)))
    (cos_deg_lower64 hg (le_trans (by norm_num) h.lo)
      (fun n e => hn (2 * n + 1) (by rw [e]; push_cast; ring)))
  linear_combination (Real.pi / 5760) * hX

/-- **At `a = 90n`** the positive path reads the table at `n mod 4`. -/
private theorem dhPos_exact (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn)
    {a : Binary64} (h : DhIn a) {n : ℤ} (hn : val a = 90 * n) :
    dhPos kt fn a = ExecFloat.Binary.ofNatBits ((ppTab fn).getD (n % 4).toNat 0).toNat := by
  obtain ⟨K, m, hidx, yf, yb, -, hX⟩ := dhRed_spec h
  have hy : val (dgY (dhR a)).1 = 45 * ((64 * (n - 4 * m) - K : ℤ) : ℝ) := by
    rw [hn] at hX; push_cast; linarith only [hX]
  have hK : K = 64 * (n - 4 * m) := by
    rw [hy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 45)] at yb
    have h1 : |((64 * (n - 4 * m) - K : ℤ) : ℝ)| < 1 := by linarith only [yb]
    have h2 : |64 * (n - 4 * m) - K| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2; omega
  have hy0 : val (dgY (dhR a)).1 = 0 := by rw [hy, hK]; simp
  have hex : ppExact (dgY (dhR a)).1 (pfIdx (dgY (dhR a)).2) := by
    rw [ppExact_iff, word_zero_iff yf]; exact ⟨hy0, by omega⟩
  unfold dhPos
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
  congr 3
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (3#32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem trig90 (n : ℤ) :
    (n % 4 = 0 → Real.sin (Real.pi * (90 * n / 180)) = 0 ∧ Real.cos (Real.pi * (90 * n / 180)) = 1) ∧
    (n % 4 = 1 → Real.sin (Real.pi * (90 * n / 180)) = 1 ∧ Real.cos (Real.pi * (90 * n / 180)) = 0) ∧
    (n % 4 = 2 → Real.sin (Real.pi * (90 * n / 180)) = 0 ∧ Real.cos (Real.pi * (90 * n / 180)) = -1) ∧
    (n % 4 = 3 → Real.sin (Real.pi * (90 * n / 180)) = -1 ∧ Real.cos (Real.pi * (90 * n / 180)) = 0) := by
  have e : ∀ r : ℤ, n = 4 * (n / 4) + r →
      Real.pi * (90 * n / 180) = r * Real.pi / 2 + (n / 4 : ℤ) * (2 * Real.pi) := by
    intro r h
    have : (n : ℝ) = 4 * ((n / 4 : ℤ) : ℝ) + r := by exact_mod_cast h
    rw [this]; ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e 0 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; simp
  · rw [e 1 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; simp
  · rw [e 2 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    push_cast; rw [show 2 * Real.pi / 2 = Real.pi by ring]; simp
  · rw [e 3 (by omega), Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    push_cast
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi]
    simp

/-- **At `a = 90n` off the zeros and poles** the positive path is the exact value. -/
private theorem dhPos_exact_val (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn)
    {a : Binary64} (h : DhIn a) {n : ℤ} (hn : val a = 90 * n) (hns : ¬ difSpecial fn (val a)) :
    Fin64 (dhPos kt fn a) ∧ val (dhPos kt fn a) = pifR fn (val a / 180) := by
  rw [dhPos_exact kt fn h hn]
  obtain ⟨h0, h1, h2, h3⟩ := trig90 n
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hevn : ∀ k : ℤ, n = 2 * k → val a = 180 * k := fun k hk => by rw [hn, hk]; push_cast; ring
  have hodd : ∀ k : ℤ, n = 2 * k + 1 → val a = 180 * k + 90 := fun k hk => by
    rw [hn, hk]; push_cast; ring
  cases fn with
  | sin =>
    simp only [pifR, hn]
    rcases hr with h | h | h | h
    · exact absurd ⟨n / 2, hevn _ (by omega)⟩ hns
    · rw [(h1 h).1, h]; exact one_decodes64
    · exact absurd ⟨n / 2, hevn _ (by omega)⟩ hns
    · rw [(h3 h).1, h]; exact mone_decodes64
  | cos =>
    simp only [pifR, hn]
    rcases hr with h | h | h | h
    · rw [(h0 h).2, h]; exact one_decodes64
    · exact absurd ⟨n / 2, hodd _ (by omega)⟩ hns
    · rw [(h2 h).2, h]; exact mone_decodes64
    · exact absurd ⟨n / 2, hodd _ (by omega)⟩ hns
  | tan => exact absurd ⟨n, hn⟩ hns

/-! ## Tiny inputs -/

private theorem rad_err : |(5030569068109113 / 2 ^ 58 : ℝ) - Real.pi / 180| ≤ 1 / 2 ^ 61 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  simp only [Mathri.Real.piLo, Mathri.Real.piHi] at h1 h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- `RN(x·RN(π/180))` is within one ulp of a value within `2^-110` relative of `πx/180`. -/
private theorem tiny_mul {x : Binary64} (hx : Fin64 x) (hs : |val x| < 1 / 2 ^ 54) {R : ℝ}
    (hR : |R - Real.pi * (val x / 180)| ≤ 1 / 2 ^ 110 * |Real.pi * (val x / 180)|) :
    Fin64 (x * ExecFloat.Binary.ofNatBits wRad) ∧
      |val (x * ExecFloat.Binary.ofNatBits wRad) - R| ≤ ulp R := by
  obtain ⟨-, -, -, -, ⟨hPf, hPv⟩⟩ := dhConsts
  push_cast at hPv
  set X := val x
  have hX0 := abs_nonneg X
  have hy : |Real.pi * (X / 180)| = Real.pi / 180 * |X| := by
    rw [show Real.pi * (X / 180) = Real.pi / 180 * X by ring, abs_mul, abs_of_pos (by positivity)]
  have hf : Fin64 (x * ExecFloat.Binary.ofNatBits wRad) := mul_fin hx hPf (by
    rw [hPv]; refine fin_le ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5030569068109113 / 2 ^ 58)]
    linarith only [hs, hX0])
  refine ⟨hf, ?_⟩
  rw [mul_val hf, hPv]
  refine faithful ?_
  have e1 : |X * (5030569068109113 / 2 ^ 58) - Real.pi * (X / 180)| ≤ |X| * (1 / 2 ^ 61) := by
    rw [show X * (5030569068109113 / 2 ^ 58) - Real.pi * (X / 180) =
      X * ((5030569068109113 / 2 ^ 58) - Real.pi / 180) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left rad_err hX0
  rw [hy] at hR
  have hr : 1 / 58 * |X| ≤ Real.pi / 180 * |X| :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d2]) hX0
  have hRlo : Real.pi / 180 * |X| * (1 - 1 / 2 ^ 110) ≤ |R| := by
    have := abs_sub_abs_le_abs_sub (Real.pi * (X / 180)) R
    rw [abs_sub_comm, hy] at this; linarith only [this, hR]
  have hr2 : Real.pi / 180 * |X| ≤ 1 / 45 * |X| :=
    mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) hX0
  have hu := half_ulp64 R
  have := abs_sub_le (X * (5030569068109113 / 2 ^ 58)) (Real.pi * (X / 180)) R
  rw [abs_sub_comm (Real.pi * (X / 180)) R] at this
  linarith only [this, e1, hR, hRlo, hr, hr2, hu, hX0]

private theorem tiny_cos {Y : ℝ} (hs : |Y| < 1 / 2 ^ 60) :
    |1 - Real.cos (Real.pi * Y)| ≤ ulp (Real.cos (Real.pi * Y)) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * Y)
  have h2 := Real.cos_le_one (Real.pi * Y)
  have hy : |Real.pi * Y| ≤ 1 / 2 ^ 58 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_lt_four.le hs.le (abs_nonneg _) (by norm_num)
    linarith only [this]
  have h3 : (Real.pi * Y) ^ 2 ≤ 1 / 2 ^ 116 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith only [this]
  have hu := ulp_ge (Real.cos (Real.pi * Y))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
    abs_of_pos (by linarith only [h1, h3] : 0 < Real.cos (Real.pi * Y))] at hu
  rw [abs_of_nonneg (by linarith only [h2])]
  linarith only [hu, h1, h3]

/-! ## The branches -/

theorem dhF_nan (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64}
    (hx : ¬ Fin64 x) : ExecFloat.Binary.isNaN (dhF kt fn x) = true := by
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
    by_contra h; exact hx ((fin_iff_word64 x).2 h)
  have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  unfold dhF; dsimp only
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
  simp only [hf1, ↓reduceIte]
  decide

private theorem dhF_tiny (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64}
    (hx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 969 * 2 ^ 52) :
    dhF kt fn x = dhTiny fn x ∧ |val x| < 1 / 2 ^ 54 := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  refine ⟨?_, ?_⟩
  · unfold dhF; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      show (0x3c90000000000000#64).toNat = 969 * 2 ^ 52 from rfl]
    simp only [hf1, h, ↓reduceIte]
  · have := abs_lt_of_word hx (T := 969) (by norm_num) (by omega)
    rwa [show (2 : ℝ) ^ ((969 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 54 by norm_num] at this

/-- What the main path works on. -/
structure Wrapped64 (x b : Binary64) : Prop where
  inp : DhIn b
  per : ∃ q : ℤ, |val x| = val b + 360 * q

/-- The wrapped `|x|`. -/
def dhB (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  (dhW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)).toNat

private theorem dhF_main (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64}
    (hx : Fin64 x) (h : 969 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    dhF kt fn x = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (dhPos kt fn (dhB x))) ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat ∧ Wrapped64 x (dhB x) := by
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
  have hh : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 969 * 2 ^ 52 := by omega
  refine ⟨?_, ?_⟩
  · unfold dhF; dsimp only
    rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl,
      show (0x3c90000000000000#64).toNat = 969 * 2 ^ 52 from rfl]
    simp only [hf1, hh, ↓reduceIte]
    rfl
  · obtain ⟨haf, hav⟩ := absw_spec hx (by omega)
    set a : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) with had
    have haw : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
    have hword : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) := by
      apply BitVec.eq_of_toNat_eq
      rw [F64.word64_abs_toNat, haw, BitVec.toNat_ofNat]; omega
    obtain ⟨-, bf, bw, hb⟩ := dhW_spec haf (by rw [haw]; omega) (by rw [hav]; exact abs_nonneg _)
      (b := dhB x) (by rw [← hword]; rfl)
    have hlo := (le_abs_of_word hx (T := 969) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((969 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 54 by norm_num] at hlo
    rw [← hav] at hlo
    rcases hb with ⟨b1, b2⟩ | ⟨-, b2, b3, b4⟩
    · have hlt := abs_lt_of_word haf (T := 1078) (by norm_num) (by rw [← b2]; omega)
      rw [show (2 : ℝ) ^ ((1078 : ℕ) - 1023 : ℤ) = 2 ^ 55 by norm_num, hav, abs_abs, ← hav] at hlt
      exact ⟨⟨bf, bw, by rw [b2]; exact hlo, by rw [b2]; linarith only [hlt]⟩, 0, by rw [← hav, b2]; simp⟩
    · exact ⟨⟨bf, bw, by linarith only [b2], b3⟩, by rw [← hav]; exact b4⟩

/-! ## The accuracy off the zeros and poles -/

private theorem ulp_nonneg64 (v : ℝ) : 0 ≤ ulp v :=
  le_trans (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)) (ulp_ge v)

private theorem acc_exact {p : ℤ} {d : Binary64} {v : ℝ} (hf : Fin64 d) (hv : val d = v) :
    Acc64 (some p) d v := by
  refine ⟨hf, ?_⟩
  show |val d - v| ≤ (2 : ℝ) ^ p * ulp v
  rw [hv, sub_self, abs_zero]; exact mul_nonneg (zpow_pos (by norm_num) _).le (ulp_nonneg64 v)

private theorem acc_of1 {p : ℤ} (hp : 0 ≤ p) {d : Binary64} {v : ℝ} (hf : Fin64 d) (h : |val d - v| ≤ ulp v) :
    Acc64 (some p) d v :=
  ⟨hf, h.trans (le_mul_of_one_le_left (ulp_nonneg64 v) (one_le_zpow₀ (by norm_num) hp))⟩

private theorem acc_neg64 {p : ℤ} {d : Binary64} {v : ℝ} (h : Acc64 (some p) d v) : Acc64 (some p) (-d) (-v) := by
  obtain ⟨hf, h⟩ := h
  refine ⟨neg_fin hf, ?_⟩
  show |val (-d) - -v| ≤ (2 : ℝ) ^ p * ulp (-v)
  rw [val_neg hf, F64.ulp_neg, show -val d - -v = -(val d - v) by ring, abs_neg]
  exact h

private theorem xor_zero_eq (d : Binary64) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d) ^^^ 0#64).toNat) : Binary64) = d := by
  rw [BitVec.xor_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 d),
    ExecFloat.Binary.ofNatBits_toNatBits]

private theorem sgn_odd {fn : PiFn} (hc : fn ≠ .cos) (ux : BitVec 64) :
    ppSgn fn ux = ux &&& 0x8000000000000000#64 := by
  cases fn
  · rfl
  · exact absurd rfl hc
  · rfl

/-- **The accuracy off the special points.** -/
theorem dhF_acc {fn : PiFn} {kt : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : DhKtOK fn kt p) (hp : 0 ≤ p) {x : Binary64} (hx : Fin64 x)
    (hns : ¬ difSpecial fn (val x)) : Acc64 (some p) (dhF kt fn x) (pifR fn (val x / 180)) := by
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) (969 * 2 ^ 52) with ht | ht
  · obtain ⟨e, hs⟩ := dhF_tiny kt fn hx ht
    rw [e]
    have hs' : |val x / 180| < 1 / 2 ^ 60 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 180)]; linarith only [hs]
    cases fn with
    | sin =>
      obtain ⟨f, h⟩ := tiny_mul hx hs (tiny_sin hs')
      exact acc_of1 hp f h
    | tan =>
      obtain ⟨f, h⟩ := tiny_mul hx hs (tiny_tan hs')
      exact acc_of1 hp f h
    | cos =>
      obtain ⟨f, h1⟩ := one_decodes64
      refine acc_of1 hp f ?_
      change |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _| ≤ _
      rw [h1]; exact tiny_cos hs'
  · obtain ⟨e, hb⟩ := dhF_main kt fn hx ht
    rw [e]
    set b := dhB x
    obtain ⟨q, hq⟩ := hb.per
    have hR : pifR fn (|val x| / 180) = pifR fn (val b / 180) := by rw [hq, pifR_period]
    have hnsb : ¬ difSpecial fn (val b) := fun hs =>
      difSpecial_abs hns (by rw [hq]; exact difSpecial_period q hs)
    have hacc : Acc64 (some p) (dhPos kt fn b) (pifR fn (|val x| / 180)) := by
      rw [hR]
      by_cases h2 : ∃ n : ℤ, val b = 90 * n
      · obtain ⟨n, hn⟩ := h2
        obtain ⟨hf, hv⟩ := dhPos_exact_val kt fn hb.inp hn hnsb
        exact acc_exact hf hv
      · exact dhPos_acc fn hk hb.inp (fun n h => h2 ⟨n, h⟩)
    rw [pifR_sign]
    by_cases hc : fn = .cos
    · subst hc
      simp only [ne_eq, not_true_eq_false, false_and, ite_false]
      change Acc64 _ (ExecFloat.Binary.ofNatBits (_ ^^^ 0#64).toNat) _
      rw [xor_zero_eq]; exact hacc
    · rw [sgn_odd hc, xor_sign_eq]
      obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 969) (by norm_num) (by omega)
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [ite_eq_left hs, ite_eq_right (fun h => not_lt.2 (hpos hs) h.2)]; exact hacc
      · have hne : val x ≠ 0 := by
          intro h0
          cases fn with
          | cos => exact hc rfl
          | sin => exact hns ⟨0, by rw [h0]; simp⟩
          | tan => exact hns ⟨0, by rw [h0]; simp⟩
        rw [ite_eq_right hs, ite_eq_left ⟨hc, lt_of_le_of_ne (hneg (not_lt.1 hs)) hne⟩]
        exact acc_neg64 hacc

/-! ## The zeros and poles -/

/-- The word at `|x| = 90n`, `n ≠ 0`. -/
private theorem dhF_word (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn) {x : Binary64}
    (hx : Fin64 x) {n : ℤ} (hn : |val x| = 90 * n) (h0 : val x ≠ 0) :
    ExecFloat.Binary.toNatBits (dhF kt fn x) =
      ((ppTab fn).getD (n % 4).toNat 0 ^^^
        ppSgn fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).toNat := by
  have ht : 969 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra h
    obtain ⟨-, hs⟩ := dhF_tiny kt fn hx (not_le.1 h)
    have hp := abs_pos.2 h0
    rw [hn] at hs hp
    have h1 : (0 : ℝ) < n := by linarith only [hp]
    have h2 : (n : ℝ) < 1 := by linarith only [hs]
    have : 0 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  obtain ⟨e, hb⟩ := dhF_main kt fn hx ht
  obtain ⟨q, hq⟩ := hb.per
  rw [e, dhPos_exact kt fn hb.inp (n := n - 4 * q) (by push_cast; linarith only [hq, hn]),
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact BitVec.isLt _),
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by exact BitVec.isLt _), BitVec.ofNat_toNat,
    BitVec.setWidth_eq, show (n - 4 * q) % 4 = n % 4 by omega]

/-- `|180n + 90| = 90(2k + 1)` with `k = n` or `-n - 1`. -/
private theorem abs_odd {X : ℝ} {n : ℤ} (hn : X = 180 * n + 90) :
    |X| = 90 * ((2 * (if 0 ≤ n then n else -n - 1) + 1 : ℤ) : ℝ) := by
  rw [abs_90 hn]; push_cast; ring

private theorem abs_even {X : ℝ} {n : ℤ} (hn : X = 180 * n) :
    |X| = 90 * ((2 * (n.natAbs : ℤ) : ℤ) : ℝ) := by
  rw [abs_180 hn]; push_cast; ring

/-- The sign bit of `x`, as a mask. -/
private theorem sgn_mask (x : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 :=
  F64.sp64_sign_mask _ (toNatBits_lt64 x)

/-- `±0` at `x = ±0`. -/
private theorem dhF_at_zero (kt : BitVec 32 → Binary64 → Binary64) {fn : PiFn}
    (hc : fn ≠ .cos) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits (dhF kt fn x) = zeroOf64 x := by
  have hw := toNatBits_lt64 x
  have hz := (word_zero_iff hx).2 h0
  obtain ⟨e, -⟩ := dhF_tiny kt fn hx (by omega)
  have ex : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits (2 ^ 63) :=
    eq_zero_word hx h0
  have et : dhTiny fn x = x * ExecFloat.Binary.ofNatBits wRad := by
    cases fn
    · rfl
    · exact absurd rfl hc
    · rfl
  rw [e, et, zeroOf64]
  rcases ex with rfl | rfl <;> decide +kernel

theorem dhF_sin_zero (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    {n : ℤ} (hn : val x = 180 * n) : ExecFloat.Binary.toNatBits (dhF kt .sin x) = zeroOf64 x := by
  by_cases h0 : val x = 0
  · exact dhF_at_zero kt (by decide) hx h0
  have hw := toNatBits_lt64 x
  rw [dhF_word kt .sin hx (abs_even hn) h0, sgn_odd (by decide), sgn_mask, zeroOf64]
  rcases (by omega : (2 * (n.natAbs : ℤ) % 4).toNat = 0 ∨ (2 * (n.natAbs : ℤ) % 4).toNat = 2) with e | e <;>
    rw [e] <;> split_ifs with hs
  · rw [Nat.div_eq_of_lt hs]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl
  · rw [Nat.div_eq_of_lt hs]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl

private theorem ne_zero_of_odd {X : ℝ} {n : ℤ} (hn : X = 180 * n + 90) : X ≠ 0 := by
  intro h
  rw [h] at hn
  have : ((2 * n + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith only [hn]
  have := Int.cast_injective this
  omega

theorem dhF_cos_zero (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    {n : ℤ} (hn : val x = 180 * n + 90) : ExecFloat.Binary.toNatBits (dhF kt .cos x) = 0 := by
  rw [dhF_word kt .cos hx (abs_odd hn) (ne_zero_of_odd hn)]
  generalize (if 0 ≤ n then n else -n - 1) = k
  rcases (by omega : ((2 * k + 1) % 4).toNat = 1 ∨ ((2 * k + 1) % 4).toNat = 3) with e | e <;>
    rw [e] <;> simp [ppTab, ppSgn]

theorem dhF_tan_zero (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    {n : ℤ} (hn : val x = 180 * n) : ExecFloat.Binary.toNatBits (dhF kt .tan x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63 := by
  have hw := toNatBits_lt64 x
  by_cases h0 : val x = 0
  · rw [dhF_at_zero kt (by decide) hx h0, zeroOf64]
    have : n = 0 := by
      rw [h0] at hn
      have : (n : ℝ) = 0 := by linarith only [hn]
      exact_mod_cast this
    subst this
    have : ExecFloat.Binary.toNatBits x / 2 ^ 63 < 2 := by omega
    simp only [Int.natAbs_zero, add_zero]
    rw [Nat.mod_eq_of_lt this]
  rw [dhF_word kt .tan hx (abs_even hn) h0, sgn_odd (by decide), sgn_mask]
  rcases (by omega : ((2 * (n.natAbs : ℤ) % 4).toNat = 0 ∧ n.natAbs % 2 = 0) ∨
    ((2 * (n.natAbs : ℤ) % 4).toNat = 2 ∧ n.natAbs % 2 = 1)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
    rw [e, Nat.add_mod, e'] <;> split_ifs with hs
  · rw [Nat.div_eq_of_lt hs]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl
  · rw [Nat.div_eq_of_lt hs]; rfl
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 by omega]; rfl

theorem dhF_tan_pole (kt : BitVec 32 → Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    {n : ℤ} (hn : val x = 180 * n + 90) : ExecFloat.Binary.toNatBits (dhF kt .tan x) =
      0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63 := by
  have h0 := ne_zero_of_odd hn
  rw [dhF_word kt .tan hx (abs_odd hn) h0, sgn_odd (by decide), sgn_mask]
  have hsgn : ExecFloat.Binary.toNatBits x < 2 ^ 63 ↔ 0 ≤ n := by
    obtain ⟨s1, s2, -, -⟩ := F64.val_word_sign x hx
    constructor
    · intro h
      have := s1 h; rw [hn] at this
      have : (-1 : ℝ) < n := by linarith only [this]
      have : (-1 : ℤ) < n := by exact_mod_cast this
      omega
    · intro h
      by_contra h'
      have := s2 (not_lt.1 h')
      rw [hn] at this
      have h1 : (0 : ℝ) ≤ n := by exact_mod_cast h
      linarith only [this, h1]
  by_cases hs : 0 ≤ n
  · rw [ite_eq_left (hsgn.2 hs), ite_eq_left hs]
    rcases (by omega : (((2 * n + 1) % 4).toNat = 1 ∧ n.natAbs % 2 = 0) ∨
      (((2 * n + 1) % 4).toNat = 3 ∧ n.natAbs % 2 = 1)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> rfl
  · rw [ite_eq_right (fun h => hs (hsgn.1 h)), ite_eq_right hs]
    rcases (by omega : (((2 * (-n - 1) + 1) % 4).toNat = 1 ∧ n.natAbs % 2 = 1) ∨
      (((2 * (-n - 1) + 1) % 4).toNat = 3 ∧ n.natAbs % 2 = 0)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e, e'] <;> rfl

/-- **The promise of the binary64 `sind`, `cosd`, `tand`** (`DegSpec64`), on a kernel of the
numerator. -/
theorem dhFn_spec {ktIR : {Γ : List Ty} → Exp (.u32 :: .f64 :: Γ) .f64}
    {kt : BitVec 32 → Binary64 → Binary64} (hir : KtIR ktIR kt) {fn : PiFn} {p : ℤ}
    (hk : DhKtOK fn kt p) (hp : 0 ≤ p) (name : String) :
    DegSpec64 fn (dhFn ktIR fn name).run (some p) := by
  have hrun := dhFn_run hir fn name
  have hnan : ∀ x : Binary64, ¬ Fin64 x →
      ExecFloat.Binary.isNaN ((dhFn ktIR fn name).run x) = true := fun x hx => by
    rw [hrun]; exact dhF_nan kt fn hx
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dhF_acc hk hp hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dhF_sin_zero kt hx hn
  | cos =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dhF_acc hk hp hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dhF_cos_zero kt hx hn
  | tan =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact dhF_acc hk hp hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact dhF_tan_zero kt hx hn
    · rw [hrun]; exact dhF_tan_pole kt hx hn

end Mathri.Special.Deg
