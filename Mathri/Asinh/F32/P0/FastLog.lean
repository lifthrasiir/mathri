/-
Fast binary64 `log(v)` kernel on `1 ≤ v ≤ 2^130` in any rounding mode `m` (with FMA or FMA-free),
using the 128-entry interleaved `(IT, LH)` table of `Mathri.Asinh.F32.P0.FastTab` and the degree-4
Taylor polynomial `r·(1 - r/2 + r²/3 - r³/4)`.

- Exact `0` at `v = 1`;
- Relative error `≤ 2^-29 · log v` on `1 + 2^-13 ≤ v ≤ 2^130` in every rounding mode, with zero
  axioms.
-/
module

public import Mathri.Asinh.F32.P0.FastTab
public import Mathri.F64.Mode
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Constants of the fast binary64 `log(v)` kernel. -/
def wFastOne : Nat := 0x3ff0000000000000
def wFastMOne : Nat := 0xbff0000000000000
def wFastC2 : Nat := 0xbfe0000000000000
def wFastC3 : Nat := 0x3fd5555555555555
def wFastC4 : Nat := 0xbfd0000000000000
def wFastLn2 : Nat := 0x3fe62e42fefa39ef
def wFastHalf : Nat := 0x3fe0000000000000

abbrev fd64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

private theorem abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private theorem le_2_1023' {x : ℝ} (h : x ≤ 1000) : x ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  have h1 : (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1023 : ℕ) by norm_cast]; norm_num
  linarith only [h, h1]

/-- `fma` in any mode `m`, finite and equal to `roundAt fmt (a*b + c) m`. -/
theorem fmaM_spec' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal fma64M
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

/-- `fma` in any mode `m`, within `2u·|z| + 2η`. -/
theorem fmaM_err' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (val a * val b + val c)| ≤
        2 * u * |val a * val b + val c| + 2 * η := by
  obtain ⟨f, v⟩ := fmaM_spec' m ha hb hc hr
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

/-- `fma` in any mode `m`, exact when the exact value is on the grid. -/
theorem fmaM_exact' (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) (hg : OnGrid (val a * val b + val c)) :
    Fin64 (fma64M m a b c) ∧ val (fma64M m a b c) = val a * val b + val c := by
  obtain ⟨f, v⟩ := fmaM_spec' m ha hb hc hr
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

/-! ## Lean model and IR -/

/-- `log(v)` for `v ≥ 1` in any mode `m`, with FMA (`fma = true`) or without (`fma = false`). -/
noncomputable def fastLogM (fma : Bool) (m : Mode) (T : List (BitVec 64)) (v : Binary64) : Binary64 :=
  let vb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  let k := (vb >>> 52) - 1023#64
  let j2 := ((vb >>> 45) &&& 127#64) <<< 1
  let mv : Binary64 := ExecFloat.Binary.ofNatBits ((vb &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat
  let inv : Binary64 := ExecFloat.Binary.ofNatBits (T.getD ((j2.setWidth 32).toNat % T.length) 0).toNat
  let lh : Binary64 := ExecFloat.Binary.ofNatBits (T.getD (((j2 + 1#64).setWidth 32).toNat % T.length) 0).toNat
  let kd := cvt64M m k
  if fma then
    let r := fma64M m mv inv (fd64 wFastMOne)
    let r2 := mul64M m r r
    let P := fma64M m r2 (fma64M m r (fd64 wFastC4) (fd64 wFastC3))
      (fma64M m r (fd64 wFastC2) (fd64 wFastOne))
    fma64M m r P (fma64M m kd (fd64 wFastLn2) lh)
  else
    let r := sub64M m (mul64M m mv inv) (fd64 wFastOne)
    let r2 := mul64M m r r
    let P := add64M m (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))
      (mul64M m r2 (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))
    add64M m (add64M m (mul64M m kd (fd64 wFastLn2)) lh) (mul64M m r P)

/-- IR for `fastLogM` on `v` (variable 0). -/
def fastLogIR (fma : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- vb: [vb, v]
  .note (.rem "\nlog(v) for v >= 1: v = 2^k*m with 1 <= m < 2, and log v = k*log 2 + LH[j] +") <|
  .note (.rem "log(1 + r), r = m*IT[j] - 1, where j is the top 7 bits of the mantissa. The") <|
  .note (.rem "table holds IT and LH interleaved.") <|
  .let_ "vb" (.bits64 (v# 0))
  -- k: [k, vb, v]
  (.let_ "k" (.isub (.shr (v# 0) 52) (.word 1023#64))
  -- j2: [j2, k, vb, v]
  (.let_ "j2" (.shl (.and (.shr (v# 1) 45) (.word 127#64)) 1)
  -- mv: [mv, j2, k, vb, v]
  (.note (.rem "mv = m: the mantissa of v with the exponent of 1") <|
  .let_ "mv" (.ofBits64 (.iadd (.and (v# 2) (.word 0x000fffffffffffff#64))
      (.word 0x3ff0000000000000#64)))
  -- inv: [inv, mv, j2, k, vb, v]
  (.let_ "inv" (.ofBits64 (.table "" T (.trunc (v# 1))))
  -- lh: [lh, inv, mv, j2, k, vb, v]
  (.let_ "lh" (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 1#64)))))
  -- kd: [kd, lh, inv, mv, j2, k, vb, v]
  (.let_ "kd" (.cvt64 (v# 4))
  (if fma then
    -- r: [r, kd, lh, inv, mv, ...]
    .note (.rem "log(1 + r) ~ r*P(r), P = 1 - r/2 + r^2/3 - r^3/4 (Estrin with FMA)") <|
    .let_ "r" (.fma64 (v# 3) (v# 2) (.f64 wFastMOne))
    -- r2: [r2, r, kd, lh, ...]
    (.let_ "r2" (.mul64 (v# 0) (v# 0))
    -- P: [P, r2, r, kd, lh, ...]
    (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 1) (.f64 wFastC4) (.f64 wFastC3))
        (.fma64 (v# 1) (.f64 wFastC2) (.f64 wFastOne)))
      (.fma64 (v# 2) (v# 0) (.fma64 (v# 3) (.f64 wFastLn2) (v# 4)))))
  else
    -- r: [r, kd, lh, inv, mv, ...]
    .note (.rem "log(1 + r) ~ r*P(r), P = 1 - r/2 + r^2/3 - r^3/4, without FMA; the large terms") <|
    .note (.rem "are added first") <|
    .let_ "r" (.sub64 (.mul64 (v# 3) (v# 2)) (.f64 wFastOne))
    -- r2: [r2, r, kd, lh, ...]
    (.let_ "r2" (.mul64 (v# 0) (v# 0))
    -- P: [P, r2, r, kd, lh, ...]
    (.let_ "P" (.add64 (.add64 (.f64 wFastOne) (.mul64 (v# 1) (.f64 wFastC2)))
        (.mul64 (v# 0) (.add64 (.f64 wFastC3) (.mul64 (v# 1) (.f64 wFastC4)))))
      (.add64 (.add64 (.mul64 (v# 3) (.f64 wFastLn2)) (v# 4)) (.mul64 (v# 2) (v# 0))))))))))))

theorem fastLogIR_evalM (fma : Bool) (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64))
    {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    (fastLogIR fma T).evalM m pool (.cons v ρ) = fastLogM fma m T v := by
  cases fma <;> simp only [fastLogIR, fastLogM, fd64, cvt64M, add64M, sub64M, mul64M, fma64M,
    Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte]

/-! ## Constant decodings -/

private theorem dec_one : Fin64 (fd64 wFastOne) ∧ val (fd64 wFastOne) = 1 := by
  have := of_decodes (w := wFastOne) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_mone : Fin64 (fd64 wFastMOne) ∧ val (fd64 wFastMOne) = -1 := by
  have := of_decodes (w := wFastMOne) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_c2 : Fin64 (fd64 wFastC2) ∧ val (fd64 wFastC2) = -1 / 2 := by
  have := of_decodes (w := wFastC2) (q := -1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_c3 : Fin64 (fd64 wFastC3) ∧ |val (fd64 wFastC3) - 1 / 3| ≤ 1 / 2 ^ 53 := by
  have := of_decodes (w := wFastC3) (q := 6004799503160661 / 18014398509481984) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_c4 : Fin64 (fd64 wFastC4) ∧ val (fd64 wFastC4) = -1 / 4 := by
  have := of_decodes (w := wFastC4) (q := -1 / 4) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem dec_ln2 : Fin64 (fd64 wFastLn2) ∧ |val (fd64 wFastLn2) - Real.log 2| ≤ 1 / 2 ^ 52 := by
  have := of_decodes (w := wFastLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  refine ⟨this.1, ?_⟩
  rw [this.2, abs_le]; push_cast; constructor <;> linarith only [l1, l2]

theorem dec_half : Fin64 (fd64 wFastHalf) ∧ val (fd64 wFastHalf) = 1 / 2 := by
  have := of_decodes (w := wFastHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## Bit extraction for `1 ≤ val v ≤ 2^130` -/

private theorem fast_j2_nat (w : ℕ) :
    ((((BitVec.ofNat 64 w >>> 45) &&& 127#64) <<< 1).setWidth 32).toNat % 256 =
      2 * ((w / 2 ^ 45) % 128) := by
  have h0 : (BitVec.ofNat 64 w >>> 45).toNat = (w % 2 ^ 64) / 2 ^ 45 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : ((BitVec.ofNat 64 w >>> 45) &&& 127#64).toNat = (w / 2 ^ 45) % 128 := by
    rw [BitVec.toNat_and, h0]
    have : (127#64).toNat = 2 ^ 7 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : (((BitVec.ofNat 64 w >>> 45) &&& 127#64) <<< 1).toNat = 2 * ((w / 2 ^ 45) % 128) := by
    rw [BitVec.toNat_shiftLeft, h1]; simp only [Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

private theorem fast_j2_1_nat (w : ℕ) :
    (((((BitVec.ofNat 64 w >>> 45) &&& 127#64) <<< 1) + 1#64).setWidth 32).toNat % 256 =
      2 * ((w / 2 ^ 45) % 128) + 1 := by
  have h0 : (BitVec.ofNat 64 w >>> 45).toNat = (w % 2 ^ 64) / 2 ^ 45 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; simp [Nat.shiftRight_eq_div_pow]
  have h1 : ((BitVec.ofNat 64 w >>> 45) &&& 127#64).toNat = (w / 2 ^ 45) % 128 := by
    rw [BitVec.toNat_and, h0]
    have : (127#64).toNat = 2 ^ 7 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h2 : ((((BitVec.ofNat 64 w >>> 45) &&& 127#64) <<< 1) + 1#64).toNat =
      2 * ((w / 2 ^ 45) % 128) + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth, h2]; omega

private theorem fast_decomp {v : Binary64} (fv : Fin64 v) (hv1 : 1 ≤ val v) (hv2 : val v ≤ 2 ^ 130) :
    let w : ℕ := ExecFloat.Binary.toNatBits v
    let vb : BitVec 64 := BitVec.ofNat 64 w
    let k : ℕ := w / 2 ^ 52 - 1023
    let j : ℕ := (w / 2 ^ 45) % 128
    let mv : Binary64 := ExecFloat.Binary.ofNatBits ((vb &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat
    k ≤ 130 ∧ j < 128 ∧
      ((vb >>> 52) - 1023#64).toNat = k ∧
      Fin64 mv ∧ val v = val mv * (2 : ℝ) ^ (k : ℤ) ∧
      1 + (j : ℝ) / 128 ≤ val mv ∧ val mv < 1 + ((j : ℝ) + 1) / 128 := by
  set w : ℕ := ExecFloat.Binary.toNatBits v
  set vb : BitVec 64 := BitVec.ofNat 64 w
  have hw := toNatBits_lt64 v
  have hpos : w < 2 ^ 63 := by
    by_contra hc
    have hge : 2 ^ 63 ≤ w := by omega
    have he : w / 2 ^ 52 % 2048 ≠ 2047 := (fin_iff_word64 v).1 fv
    have hsign : ExecFloat.Binary.toNatBits v / 2 ^ 63 = 1 := by change w / 2 ^ 63 = 1; omega
    by_cases h0 : w / 2 ^ 52 % 2048 = 0
    · have hval := val_of_word_sub v h0
      rw [hsign] at hval; simp only [↓reduceIte] at hval
      have : (0 : ℝ) ≤ ((ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by positivity
      linarith only [hval, hv1, this]
    · have hval := val_of_word v fv h0
      rw [hsign] at hval; simp only [↓reduceIte] at hval
      have : (0 : ℝ) ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) *
          (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits v / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
      linarith only [hval, hv1, this]
  have hsign0 : ExecFloat.Binary.toNatBits v / 2 ^ 63 = 0 := by change w / 2 ^ 63 = 0; omega
  have hexp_ne0 : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro h0
    have hval := val_of_word_sub v h0
    rw [hsign0] at hval
    have hite : (if (0 : ℕ) = 1 then (-1 : ℝ) else 1) = 1 := ite_eq_right (by norm_num)
    rw [hite, one_mul] at hval
    have hlt : ((ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) < (2 : ℝ) ^ 52 := by
      exact_mod_cast Nat.mod_lt w (by positivity)
    have hpow : (2 : ℝ) ^ 52 * (2 : ℝ) ^ (-1074 : ℤ) < 1 := by
      rw [show (2 : ℝ) ^ 52 = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact (zpow_le_zpow_right₀ (by norm_num) (show (52 : ℤ) + -1074 ≤ -1 by norm_num)).trans_lt (by norm_num)
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
    nlinarith only [hval, hv1, hlt, hpow, hp]
  have hv_word := val_of_word v fv hexp_ne0
  have he_eq : ExecFloat.Binary.toNatBits v / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  have hite0 : (if (0 : ℕ) = 1 then (-1 : ℝ) else 1) = 1 := ite_eq_right (by norm_num)
  rw [hsign0, he_eq, hite0, one_mul] at hv_word
  set e := w / 2 ^ 52
  have he_lo : 1023 ≤ e := by
    by_contra hc
    have hle : (e : ℤ) - 1075 ≤ -53 := by omega
    have hz : (2 : ℝ) ^ ((e : ℤ) - 1075) ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
    have hlt : ((2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) < (2 : ℝ) ^ 53 := by
      have : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt w (by positivity)
      exact_mod_cast (show 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 by omega)
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((e : ℤ) - 1075) := by positivity
    have h1 : (2 : ℝ) ^ 53 * (2 : ℝ) ^ (-53 : ℤ) = 1 := by norm_num
    nlinarith only [hv_word, hv1, hz, hlt, hp, h1]
  have he_hi : e ≤ 1153 := by
    by_contra hc
    have hge : (79 : ℤ) ≤ (e : ℤ) - 1075 := by omega
    have hz : (2 : ℝ) ^ (79 : ℤ) ≤ (2 : ℝ) ^ ((e : ℤ) - 1075) := zpow_le_zpow_right₀ (by norm_num) hge
    have hgeM : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have hbig : (2 : ℝ) ^ 52 * (2 : ℝ) ^ (79 : ℤ) = (2 : ℝ) ^ 131 := by norm_num
    have h130 : (2 : ℝ) ^ 130 < (2 : ℝ) ^ 131 := by norm_num
    nlinarith only [hv_word, hv2, hz, hgeM, hbig, h130]
  -- Properties of mv
  set wm := ((vb &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat
  have hwm : wm = 1023 * 2 ^ 52 + w % 2 ^ 52 := by
    have ha : (vb &&& 0x000fffffffffffff#64).toNat = w % 2 ^ 52 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
      have : (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 := rfl
      rw [this, Nat.and_two_pow_sub_one_eq_mod]
    have hm_lt : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt w (by positivity)
    rw [show wm = ((vb &&& 0x000fffffffffffff#64).toNat + (0x3ff0000000000000#64).toNat) % 2 ^ 64 from
      BitVec.toNat_add _ _]
    rw [ha, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    omega
  have hwm_lt : wm < 2 ^ 64 := by
    have : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt w (by positivity)
    omega
  set mv : Binary64 := ExecFloat.Binary.ofNatBits wm
  have htb : ExecFloat.Binary.toNatBits mv = wm := toNatBits_ofNatBits64 wm hwm_lt
  have fmv : Fin64 mv := (fin_iff_word64 mv).2 (by rw [htb, hwm]; have := Nat.mod_lt w (by positivity : 0 < 2 ^ 52); omega)
  have vmv : val mv = ((2 ^ 52 + ExecFloat.Binary.toNatBits v % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
    have h := val_of_word mv fmv (by rw [htb, hwm]; have := Nat.mod_lt w (by positivity : 0 < 2 ^ 52); omega)
    have hm1 : wm / 2 ^ 63 = 0 := by have := Nat.mod_lt w (by positivity : 0 < 2 ^ 52); omega
    have hm2 : wm / 2 ^ 52 % 2048 = 1023 := by have := Nat.mod_lt w (by positivity : 0 < 2 ^ 52); omega
    have hm3 : wm % 2 ^ 52 = w % 2 ^ 52 := by have := Nat.mod_lt w (by positivity : 0 < 2 ^ 52); omega
    rw [htb, hm1, hm2, hm3, hite0, one_mul] at h
    exact h
  refine ⟨by omega, Nat.mod_lt _ (by norm_num), ?_, fmv, ?_, ?_, ?_⟩
  · have h1 : (vb >>> 52).toNat = w / 2 ^ 52 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_sub, h1, show (1023#64).toNat = 1023 from rfl]
    omega
  · rw [hv_word, vmv, mul_assoc, ← zpow_add₀ (by norm_num),
      show (-52 : ℤ) + ((w / 2 ^ 52 - 1023 : ℕ) : ℤ) = ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 by omega]
  · -- 1 + j/128 ≤ val mv
    have hj_eq : (w / 2 ^ 45) % 128 = (w % 2 ^ 52) / 2 ^ 45 := by omega
    have hdiv : (w % 2 ^ 52) / 2 ^ 45 * 2 ^ 45 ≤ w % 2 ^ 52 := Nat.div_mul_le_self _ _
    have hdivR : (((w / 2 ^ 45) % 128 : ℕ) : ℝ) * (2 : ℝ) ^ 45 ≤ ((w % 2 ^ 52 : ℕ) : ℝ) := by
      rw [hj_eq]; exact_mod_cast hdiv
    rw [vmv]; push_cast
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    linarith only [hdivR]
  · -- val mv < 1 + (j + 1)/128
    have hj_eq : (w / 2 ^ 45) % 128 = (w % 2 ^ 52) / 2 ^ 45 := by omega
    have hdiv : w % 2 ^ 52 < ((w % 2 ^ 52) / 2 ^ 45 + 1) * 2 ^ 45 := by omega
    have hdivR : ((w % 2 ^ 52 : ℕ) : ℝ) < ((((w / 2 ^ 45) % 128 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ 45 := by
      rw [hj_eq]; exact_mod_cast hdiv
    rw [vmv]; push_cast
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
    linarith only [hdivR]

/-! ## Polynomial approximation to `log(1 + r)` -/

private theorem log_poly4_err {r : ℝ} (hr : |r| ≤ 1 / 128) :
    |Real.log (1 + r) - r * (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4)| ≤ |r| / 2 ^ 30 := by
  have hr1 : |r| < 1 := by linarith only [hr]
  have ht := Mathri.Real.log_one_add_taylor hr1 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ht
  have ht' : |Real.log (1 + r) - (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5)| ≤
      |r| ^ 6 / (1 - |r|) := by
    convert ht using 2; ring
  have eq1 : Real.log (1 + r) - r * (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4) =
      (Real.log (1 + r) - (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5)) + r ^ 5 / 5 := by ring
  rw [eq1]
  have htri := abs_add_le (Real.log (1 + r) - (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 + r ^ 5 / 5)) (r ^ 5 / 5)
  have h5 : |r ^ 5 / 5| = |r| * |r| ^ 4 / 5 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; ring
  have h6 : |r| ^ 6 / (1 - |r|) ≤ |r| * |r| ^ 4 * (1 / 127) := by
    have h127 : (127 : ℝ) / 128 ≤ 1 - |r| := by linarith only [hr]
    have hden : 0 < 1 - |r| := by linarith only [hr]
    rw [div_le_iff₀ hden]
    have hr5 : |r| ^ 6 = |r| * |r| ^ 4 * |r| := by ring
    rw [hr5]
    have hnn : 0 ≤ |r| * |r| ^ 4 := by positivity
    have hmul : |r| * |r| ^ 4 * |r| ≤ |r| * |r| ^ 4 * (1 / 128) :=
      mul_le_mul_of_nonneg_left hr hnn
    have hmul2 : |r| * |r| ^ 4 * (1 / 127) * (127 / 128) ≤ |r| * |r| ^ 4 * (1 / 127) * (1 - |r|) :=
      mul_le_mul_of_nonneg_left h127 (by positivity)
    linarith only [hmul, hmul2]
  have hr4 : |r| ^ 4 ≤ (1 / 128 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg r) hr 4
  have hcomb : |r| * |r| ^ 4 * (1 / 5 + 1 / 127) ≤ |r| * ((1 / 128 : ℝ) ^ 4 * (1 / 5 + 1 / 127)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr4 (by norm_num)) (abs_nonneg r)
  have hc : (1 / 128 : ℝ) ^ 4 * (1 / 5 + 1 / 127) ≤ 1 / 2 ^ 30 := by norm_num
  have hfin : |r| * ((1 / 128 : ℝ) ^ 4 * (1 / 5 + 1 / 127)) ≤ |r| * (1 / 2 ^ 30) :=
    mul_le_mul_of_nonneg_left hc (abs_nonneg r)
  linarith only [htri, ht', h5, h6, hcomb, hfin]

/-- Evaluation error of `P(r)` for both `fma = true` and `fma = false`. -/
private theorem fastPoly_spec (fma : Bool) (m : Mode) {r : Binary64} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 120) :
    let r2 := mul64M m r r
    let P := if fma then
        fma64M m r2 (fma64M m r (fd64 wFastC4) (fd64 wFastC3))
          (fma64M m r (fd64 wFastC2) (fd64 wFastOne))
      else
        add64M m (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))
          (mul64M m r2 (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))
    Fin64 P ∧ |val P - (1 - val r / 2 + val r ^ 2 / 3 - val r ^ 3 / 4)| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f1, v1⟩ := dec_one
  obtain ⟨f2, v2⟩ := dec_c2
  obtain ⟨f3, e3⟩ := dec_c3
  obtain ⟨f4, v4⟩ := dec_c4
  have hc3a : |val (fd64 wFastC3)| ≤ 34 / 100 := by
    have := abs_le_of_sub e3; norm_num at this; linarith only [this]
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 70 := by have := η_le; linarith only [this]
  have hrr : |val r * val r| ≤ (1 / 120) * (1 / 120) := pm hr hr
  obtain ⟨fr2, er2⟩ := mulM_err m fr fr (le_2_1023' (by linarith only [hrr]))
  rw [h2u] at er2
  have er2' : |val (mul64M m r r) - val r ^ 2| ≤ 1 / 2 ^ 65 := by
    rw [sq]; linarith only [er2, hrr, h2η]
  have hr2a : |val (mul64M m r r)| ≤ 1 / 14000 := by
    have := abs_le_of_sub er2'; rw [sq] at this; linarith only [this, hrr]
  cases fma
  · -- FMA-free path
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g1, e1⟩ := mulM_err m fr f4 (by rw [v4, abs_mul, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)]; linarith only [hr])
    rw [v4, h2u] at e1
    have h1a : |val (mul64M m r (fd64 wFastC4))| ≤ 1 / 400 := by
      have := abs_le_of_sub e1
      have hrc : |val r * (-1 / 4)| ≤ 1 / 480 := by rw [abs_mul]; norm_num; linarith only [hr]
      linarith only [this, hrc, h2η]
    have e1' : |val (mul64M m r (fd64 wFastC4)) - val r * (-1 / 4)| ≤ 1 / 2 ^ 60 := by
      have hrc : |val r * (-1 / 4)| ≤ 1 / 480 := by rw [abs_mul]; norm_num; linarith only [hr]
      linarith only [e1, hrc, h2η]
    obtain ⟨g2, e2⟩ := addM_err m f3 g1 (by
      have := abs_add_le (val (fd64 wFastC3)) (val (mul64M m r (fd64 wFastC4)))
      linarith only [this, hc3a, h1a])
    rw [h2u] at e2
    have h2a : |val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))| ≤ 35 / 100 := by
      have := abs_le_of_sub e2
      have htri := abs_add_le (val (fd64 wFastC3)) (val (mul64M m r (fd64 wFastC4)))
      linarith only [this, htri, hc3a, h1a, h2η]
    have e2' : |val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))) - (1 / 3 - val r / 4)| ≤ 2 / 2 ^ 52 := by
      have htri := abs_add_le (val (fd64 wFastC3)) (val (mul64M m r (fd64 wFastC4)))
      have eq1 : val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))) - (1 / 3 - val r / 4) =
          (val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))) - (val (fd64 wFastC3) + val (mul64M m r (fd64 wFastC4)))) +
          (val (fd64 wFastC3) - 1 / 3) + (val (mul64M m r (fd64 wFastC4)) - val r * (-1 / 4)) := by ring
      rw [eq1]
      refine (abs_add3 _ _ _).trans ?_
      linarith only [e2, htri, hc3a, h1a, e3, e1', h2η]
    obtain ⟨g3, e3m⟩ := mulM_err m fr2 g2 (by have := pm hr2a h2a; linarith only [this])
    rw [h2u] at e3m
    have h3a : |val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))| ≤ 1 / 30000 := by
      have := abs_le_of_sub e3m; have hp := pm hr2a h2a; linarith only [this, hp, h2η]
    have e3m' : |val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))) -
        val r ^ 2 * (1 / 3 - val r / 4)| ≤ 1 / 2 ^ 58 := by
      have hp := pm hr2a h2a
      have eq1 : val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))) -
          val r ^ 2 * (1 / 3 - val r / 4) =
          (val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))) -
            val (mul64M m r r) * val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))) +
          (val (mul64M m r r) - val r ^ 2) * val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))) +
          val r ^ 2 * (val (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))) - (1 / 3 - val r / 4)) := by ring
      rw [eq1]
      refine (abs_add3 _ _ _).trans ?_
      have ha := pm er2' h2a
      have hb := pm (show |val r ^ 2| ≤ (1 / 120) * (1 / 120) by rw [sq]; exact hrr) e2'
      linarith only [e3m, hp, ha, hb, h2η]
    -- 1 + r * (-1/2)
    obtain ⟨g4, e4⟩ := mulM_err m fr f2 (by rw [v2, abs_mul]; norm_num; linarith only [hr])
    rw [v2, h2u] at e4
    have h4a : |val (mul64M m r (fd64 wFastC2))| ≤ 1 / 200 := by
      have := abs_le_of_sub e4
      have hrc : |val r * (-1 / 2)| ≤ 1 / 240 := by rw [abs_mul]; norm_num; linarith only [hr]
      linarith only [this, hrc, h2η]
    have e4' : |val (mul64M m r (fd64 wFastC2)) - val r * (-1 / 2)| ≤ 1 / 2 ^ 59 := by
      have hrc : |val r * (-1 / 2)| ≤ 1 / 240 := by rw [abs_mul]; norm_num; linarith only [hr]
      linarith only [e4, hrc, h2η]
    obtain ⟨g5, e5⟩ := addM_err m f1 g4 (by rw [v1]; have := abs_add_le (1 : ℝ) (val (mul64M m r (fd64 wFastC2))); norm_num at this; linarith only [this, h4a])
    rw [v1, h2u] at e5
    have h5a : |val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))| ≤ 102 / 100 := by
      have := abs_le_of_sub e5
      have htri := abs_add_le (1 : ℝ) (val (mul64M m r (fd64 wFastC2))); norm_num at htri
      linarith only [this, htri, h4a, h2η]
    have e5' : |val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))) - (1 - val r / 2)| ≤ 2 / 2 ^ 52 := by
      have htri := abs_add_le (1 : ℝ) (val (mul64M m r (fd64 wFastC2))); norm_num at htri
      have eq1 : val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))) - (1 - val r / 2) =
          (val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))) - (1 + val (mul64M m r (fd64 wFastC2)))) +
          (val (mul64M m r (fd64 wFastC2)) - val r * (-1 / 2)) := by ring
      rw [eq1]
      refine (abs_add_le _ _).trans ?_
      linarith only [e5, htri, h4a, e4', h2η]
    obtain ⟨gP, eP⟩ := addM_err m g5 g3 (by
      have := abs_add_le (val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))))
        (val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))))
      linarith only [this, h5a, h3a])
    rw [h2u] at eP
    refine ⟨gP, ?_⟩
    have htri := abs_add_le (val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))))
      (val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))))
    have eq1 : val (add64M m (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))
        (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))) -
        (1 - val r / 2 + val r ^ 2 / 3 - val r ^ 3 / 4) =
        (val (add64M m (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))
          (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))) -
          (val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))) +
            val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))))) +
        (val (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2))) - (1 - val r / 2)) +
        (val (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4)))) -
          val r ^ 2 * (1 / 3 - val r / 4)) := by ring
    rw [eq1]
    refine (abs_add3 _ _ _).trans ?_
    linarith only [eP, htri, h5a, h3a, e5', e3m', h2η]
  · -- FMA path
    simp only [↓reduceIte]
    have hAex : |val r * (-1 / 4) + val (fd64 wFastC3)| ≤ 35 / 100 := by
      have hrc : |val r * (-1 / 4)| ≤ 1 / 480 := by rw [abs_mul]; norm_num; linarith only [hr]
      have := abs_add_le (val r * (-1 / 4)) (val (fd64 wFastC3))
      linarith only [this, hrc, hc3a]
    obtain ⟨gA, eA⟩ := fmaM_err' m fr f4 f3 (by rw [v4]; linarith only [hAex])
    rw [v4, h2u] at eA
    have hAa : |val (fma64M m r (fd64 wFastC4) (fd64 wFastC3))| ≤ 36 / 100 := by
      have := abs_le_of_sub eA; linarith only [this, hAex, h2η]
    have eA' : |val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) - (1 / 3 - val r / 4)| ≤ 2 / 2 ^ 52 := by
      have eq1 : val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) - (1 / 3 - val r / 4) =
          (val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) - (val r * (-1 / 4) + val (fd64 wFastC3))) +
          (val (fd64 wFastC3) - 1 / 3) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_; linarith only [eA, hAex, e3, h2η]
    have hBex : |val r * (-1 / 2) + 1| ≤ 101 / 100 := by
      have hrc : |val r * (-1 / 2)| ≤ 1 / 240 := by rw [abs_mul]; norm_num; linarith only [hr]
      have := abs_add_le (val r * (-1 / 2)) (1 : ℝ)
      rw [abs_one] at this
      linarith only [this, hrc]
    obtain ⟨gB, eB⟩ := fmaM_err' m fr f2 f1 (by rw [v2, v1]; linarith only [hBex])
    rw [v2, v1, h2u] at eB
    have hBa : |val (fma64M m r (fd64 wFastC2) (fd64 wFastOne))| ≤ 102 / 100 := by
      have := abs_le_of_sub eB; linarith only [this, hBex, h2η]
    have eB' : |val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)) - (1 - val r / 2)| ≤ 2 / 2 ^ 52 := by
      have eq1 : val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)) - (1 - val r / 2) =
          val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)) - (val r * (-1 / 2) + 1) := by ring
      rw [eq1]; linarith only [eB, hBex, h2η]
    have hPex : |val (mul64M m r r) * val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) +
        val (fma64M m r (fd64 wFastC2) (fd64 wFastOne))| ≤ 103 / 100 := by
      have hp := pm hr2a hAa
      have := abs_add_le (val (mul64M m r r) * val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)))
        (val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)))
      linarith only [this, hp, hBa]
    obtain ⟨gP, eP⟩ := fmaM_err' m fr2 gA gB (hPex.trans (by norm_num))
    rw [h2u] at eP
    refine ⟨gP, ?_⟩
    have eq1 : val (fma64M m (mul64M m r r) (fma64M m r (fd64 wFastC4) (fd64 wFastC3))
        (fma64M m r (fd64 wFastC2) (fd64 wFastOne))) - (1 - val r / 2 + val r ^ 2 / 3 - val r ^ 3 / 4) =
        (val (fma64M m (mul64M m r r) (fma64M m r (fd64 wFastC4) (fd64 wFastC3))
          (fma64M m r (fd64 wFastC2) (fd64 wFastOne))) -
          (val (mul64M m r r) * val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) +
            val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)))) +
        (val (mul64M m r r) - val r ^ 2) * val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) +
        val r ^ 2 * (val (fma64M m r (fd64 wFastC4) (fd64 wFastC3)) - (1 / 3 - val r / 4)) +
        (val (fma64M m r (fd64 wFastC2) (fd64 wFastOne)) - (1 - val r / 2)) := by ring
    rw [eq1]
    refine (abs_add4 _ _ _ _).trans ?_
    have ha := pm er2' hAa
    have hb := pm (show |val r ^ 2| ≤ (1 / 120) * (1 / 120) by rw [sq]; exact hrr) eA'
    linarith only [eP, hPex, ha, hb, eB', h2η]

/-! ## Modular step specs for `fastLogM` -/

private theorem fastRed_spec (fma : Bool) (m : Mode) {mv inv : Binary64} {j : ℕ} {lh : ℝ}
    (fmv : Fin64 mv) (finv : Fin64 inv) (hj : j < 128) (hE : FastTabEntry (val inv) lh j)
    (hmv_lo : 1 + (j : ℝ) / 128 ≤ val mv) (hmv_hi : val mv < 1 + ((j : ℝ) + 1) / 128) :
    let r := if fma then fma64M m mv inv (fd64 wFastMOne)
      else sub64M m (mul64M m mv inv) (fd64 wFastOne)
    Fin64 r ∧ |val r - (val mv * val inv - 1)| ≤ 3 / 2 ^ 52 ∧
      (j = 0 → val r = val mv - 1) ∧ |val r| ≤ 1 / 128 := by
  intro r
  obtain ⟨f1, v1⟩ := dec_one
  obtain ⟨fm1, vm1⟩ := dec_mone
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 60 := by have := η_le; linarith only [this]
  have hmv_ge1 : 1 ≤ val mv := by
    have : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
    linarith only [hmv_lo, this]
  have hmv_lt2 : val mv < 2 := by
    have hj' : ((j : ℝ) + 1) ≤ 128 := by exact_mod_cast (show j + 1 ≤ 128 by omega)
    linarith only [hmv_hi, hj']
  have hmi_ex : |val mv * val inv - 1| ≤ 1 / 128 := by
    by_cases hj0 : j = 0
    · obtain ⟨hi1, -⟩ := hE.zero hj0
      rw [hi1, mul_one]; rw [hj0] at hmv_lo hmv_hi
      simp only [Nat.cast_zero, zero_div, add_zero, zero_add] at hmv_lo hmv_hi
      rw [abs_le]; constructor <;> linarith only [hmv_lo, hmv_hi]
    · obtain ⟨hinv_t, -⟩ := hE.pos hj0
      set tj : ℝ := 1 + (2 * (j : ℝ) + 1) / 256 with htj_def
      have hmt : |val mv - tj| ≤ 1 / 256 := by
        rw [abs_le, htj_def]; constructor <;> linarith only [hmv_lo, hmv_hi]
      have hinv_a : |val inv| ≤ 1 := by rw [abs_of_pos (by linarith only [hE.it_lo])]; exact hE.it_hi
      have eq1 : val mv * val inv - 1 = (val mv - tj) * val inv + (tj * val inv - 1) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_
      have h1 := pm hmt hinv_a; linarith only [h1, hinv_t]
  have hmi_pos : |val mv * val inv| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [hmv_ge1]), abs_of_pos (by linarith only [hE.it_lo])]
    nlinarith only [hmv_lt2, hE.it_hi, hE.it_lo]
  have hmi_j0 : j = 0 → val mv * val inv - 1 = val mv - 1 ∧ OnGrid (val mv - 1) := by
    intro hj0
    obtain ⟨hi1, -⟩ := hE.zero hj0
    refine ⟨by rw [hi1, mul_one], ?_⟩
    have hst := sterbenz (onGrid_val fmv) (onGrid_int 1 (by norm_num))
      (by push_cast; linarith only [hmv_ge1, hmv_lt2]) (by push_cast; linarith only [hmv_ge1, hmv_lt2])
    push_cast at hst; rw [← hst]; exact onGrid_roundAt (val mv - 1)
  have htight : j ≠ 0 → |val mv * val inv - 1| ≤ 1 / 256 + 1 / 2 ^ 52 := by
    intro hj0
    obtain ⟨hinv_t, -⟩ := hE.pos hj0
    set tj : ℝ := 1 + (2 * (j : ℝ) + 1) / 256 with htj_def
    have hmt : |val mv - tj| ≤ 1 / 256 := by rw [abs_le, htj_def]; constructor <;> linarith only [hmv_lo, hmv_hi]
    have hinv_a : |val inv| ≤ 1 := by rw [abs_of_pos (by linarith only [hE.it_lo])]; exact hE.it_hi
    have eq1 : val mv * val inv - 1 = (val mv - tj) * val inv + (tj * val inv - 1) := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_
    have h1 := pm hmt hinv_a; linarith only [h1, hinv_t]
  cases fma
  · simp only [r, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fmul, emul⟩ := mulM_err m fmv finv (hmi_pos.trans (by norm_num))
    rw [h2u] at emul
    have hmul_sub : |val (mul64M m mv inv) - 1| ≤ 1 / 120 := by
      have eq1 : val (mul64M m mv inv) - 1 = (val (mul64M m mv inv) - val mv * val inv) + (val mv * val inv - 1) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_; linarith only [emul, hmi_pos, hmi_ex, h2η]
    obtain ⟨fsub, esub⟩ := subM_err m fmul f1 (by rw [v1]; linarith only [hmul_sub])
    rw [v1, h2u] at esub
    have hj0_eq : j = 0 → val (sub64M m (mul64M m mv inv) (fd64 wFastOne)) = val mv - 1 := by
      intro hj0
      obtain ⟨hi1, -⟩ := hE.zero hj0
      obtain ⟨-, hg⟩ := hmi_j0 hj0
      have hm1 : val (mul64M m mv inv) = val mv := by
        have := mulM_exact m fmv finv (hmi_pos.trans (by norm_num)) (by rw [hi1, mul_one]; exact onGrid_val fmv)
        rw [this.2, hi1, mul_one]
      have := subM_exact m fmul f1 (by rw [v1]; linarith only [hmul_sub]) (by rw [hm1, v1]; exact hg)
      rw [this.2, hm1, v1]
    have herr : |val (sub64M m (mul64M m mv inv) (fd64 wFastOne)) - (val mv * val inv - 1)| ≤ 3 / 2 ^ 52 := by
      have eq1 : val (sub64M m (mul64M m mv inv) (fd64 wFastOne)) - (val mv * val inv - 1) =
          (val (sub64M m (mul64M m mv inv) (fd64 wFastOne)) - (val (mul64M m mv inv) - 1)) +
          (val (mul64M m mv inv) - val mv * val inv) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_
      linarith only [esub, hmul_sub, emul, hmi_pos, h2η]
    refine ⟨fsub, herr, hj0_eq, ?_⟩
    by_cases hj0 : j = 0
    · rw [hj0_eq hj0]; rw [hj0] at hmv_lo hmv_hi
      simp only [Nat.cast_zero, zero_div, add_zero, zero_add] at hmv_lo hmv_hi
      rw [abs_le]; constructor <;> linarith only [hmv_lo, hmv_hi]
    · have := abs_le_of_sub herr; have ht := htight hj0; linarith only [this, ht]
  · simp only [r, ↓reduceIte]
    obtain ⟨ffma, efma⟩ := fmaM_err' m fmv finv fm1 (by rw [vm1, ← sub_eq_add_neg]; exact hmi_ex.trans (by norm_num))
    rw [vm1, ← sub_eq_add_neg, h2u] at efma
    have hj0_eq : j = 0 → val (fma64M m mv inv (fd64 wFastMOne)) = val mv - 1 := by
      intro hj0
      obtain ⟨hi1, -⟩ := hE.zero hj0
      obtain ⟨-, hg⟩ := hmi_j0 hj0
      have := fmaM_exact' m fmv finv fm1 (by rw [vm1, ← sub_eq_add_neg]; exact hmi_ex.trans (by norm_num))
        (by rw [vm1, ← sub_eq_add_neg, hi1, mul_one]; exact hg)
      rw [this.2, vm1, hi1]; ring
    refine ⟨ffma, by linarith only [efma, hmi_ex, h2η], hj0_eq, ?_⟩
    by_cases hj0 : j = 0
    · rw [hj0_eq hj0]; rw [hj0] at hmv_lo hmv_hi
      simp only [Nat.cast_zero, zero_div, add_zero, zero_add] at hmv_lo hmv_hi
      rw [abs_le]; constructor <;> linarith only [hmv_lo, hmv_hi]
    · have := abs_le_of_sub efma; have ht := htight hj0; linarith only [this, ht, hmi_ex, h2η]

private theorem fastSum_spec (fma : Bool) (m : Mode) {kd lh : Binary64} {k j : ℕ} {invR : ℝ}
    (fkd : Fin64 kd) (flh : Fin64 lh) (vkd : val kd = (k : ℝ)) (hk_le : k ≤ 130)
    (hE : FastTabEntry invR (val lh) j) :
    let S := if fma then fma64M m kd (fd64 wFastLn2) lh
      else add64M m (mul64M m kd (fd64 wFastLn2)) lh
    Fin64 S ∧ |val S - ((k : ℝ) * Real.log 2 + val lh)| ≤ 1 / 2 ^ 43 ∧
      (k = 0 → j = 0 → val S = 0) ∧ |val S| ≤ 94 := by
  intro S
  obtain ⟨fln2, eln2⟩ := dec_ln2
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 60 := by have := η_le; linarith only [this]
  have hln2_a : |val (fd64 wFastLn2)| ≤ 7 / 10 := by
    obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2; push_cast at l1 l2
    have := abs_le_of_sub eln2; rw [abs_of_pos Mathri.Real.log2_pos] at this
    linarith only [this, l1, l2]
  have hk_R : (k : ℝ) ≤ 130 := by exact_mod_cast hk_le
  have hk_0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkln : |(k : ℝ) * val (fd64 wFastLn2)| ≤ 91 := by
    rw [abs_mul, abs_of_nonneg hk_0]; nlinarith only [hk_R, hln2_a, abs_nonneg (val (fd64 wFastLn2))]
  have hklh : |(k : ℝ) * val (fd64 wFastLn2) + val lh| ≤ 92 := by
    have := abs_add_le ((k : ℝ) * val (fd64 wFastLn2)) (val lh)
    rw [abs_of_nonneg hE.lh_lo] at this; linarith only [this, hkln, hE.lh_hi]
  have hkl_err : |(k : ℝ) * val (fd64 wFastLn2) - (k : ℝ) * Real.log 2| ≤ 130 / 2 ^ 52 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk_0]; nlinarith only [hk_R, eln2, hk_0]
  cases fma
  · simp only [S, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fm, em⟩ := mulM_err m fkd fln2 (by rw [vkd]; exact hkln.trans (by norm_num))
    rw [vkd, h2u] at em
    have hma : |val (mul64M m kd (fd64 wFastLn2))| ≤ 92 := by
      have := abs_le_of_sub em; linarith only [this, hkln, h2η]
    obtain ⟨fa, ea⟩ := addM_err m fm flh (by
      have := abs_add_le (val (mul64M m kd (fd64 wFastLn2))) (val lh)
      rw [abs_of_nonneg hE.lh_lo] at this; linarith only [this, hma, hE.lh_hi])
    rw [h2u] at ea
    refine ⟨fa, ?_, ?_, ?_⟩
    · have htri := abs_add_le (val (mul64M m kd (fd64 wFastLn2))) (val lh)
      rw [abs_of_nonneg hE.lh_lo] at htri
      have eq1 : val (add64M m (mul64M m kd (fd64 wFastLn2)) lh) - ((k : ℝ) * Real.log 2 + val lh) =
          (val (add64M m (mul64M m kd (fd64 wFastLn2)) lh) - (val (mul64M m kd (fd64 wFastLn2)) + val lh)) +
          (val (mul64M m kd (fd64 wFastLn2)) - (k : ℝ) * val (fd64 wFastLn2)) +
          ((k : ℝ) * val (fd64 wFastLn2) - (k : ℝ) * Real.log 2) := by ring
      rw [eq1]; refine (abs_add3 _ _ _).trans ?_
      linarith only [ea, htri, hma, hE.lh_hi, em, hkln, hkl_err, h2η]
    · intro hk0 hj0
      obtain ⟨-, hlh0⟩ := hE.zero hj0
      have hm0 : val (mul64M m kd (fd64 wFastLn2)) = 0 := by
        have := mulM_exact m fkd fln2 (by rw [vkd]; exact hkln.trans (by norm_num))
          (by rw [vkd, hk0, Nat.cast_zero, zero_mul]; exact onGrid_zero)
        rw [this.2, vkd, hk0, Nat.cast_zero, zero_mul]
      have := addM_exact m fm flh (by rw [hm0, hlh0, add_zero, abs_zero]; positivity)
        (by rw [hm0, hlh0, add_zero]; exact onGrid_zero)
      rw [this.2, hm0, hlh0, add_zero]
    · have := abs_le_of_sub ea
      have htri := abs_add_le (val (mul64M m kd (fd64 wFastLn2))) (val lh)
      rw [abs_of_nonneg hE.lh_lo] at htri; linarith only [this, htri, hma, hE.lh_hi, h2η]
  · simp only [S, ↓reduceIte]
    obtain ⟨fa, ea⟩ := fmaM_err' m fkd fln2 flh (by rw [vkd]; exact hklh.trans (by norm_num))
    rw [vkd, h2u] at ea
    refine ⟨fa, ?_, ?_, ?_⟩
    · have eq1 : val (fma64M m kd (fd64 wFastLn2) lh) - ((k : ℝ) * Real.log 2 + val lh) =
          (val (fma64M m kd (fd64 wFastLn2) lh) - ((k : ℝ) * val (fd64 wFastLn2) + val lh)) +
          ((k : ℝ) * val (fd64 wFastLn2) - (k : ℝ) * Real.log 2) := by ring
      rw [eq1]; refine (abs_add_le _ _).trans ?_; linarith only [ea, hklh, hkl_err, h2η]
    · intro hk0 hj0
      obtain ⟨-, hlh0⟩ := hE.zero hj0
      have := fmaM_exact' m fkd fln2 flh (by rw [vkd]; exact hklh.trans (by norm_num))
        (by rw [vkd, hk0, hlh0, Nat.cast_zero, zero_mul, add_zero]; exact onGrid_zero)
      rw [this.2, vkd, hk0, hlh0, Nat.cast_zero, zero_mul, add_zero]
    · have := abs_le_of_sub ea; linarith only [this, hklh, h2η]

private theorem fastFinal_spec (fma : Bool) (m : Mode) {r P S : Binary64} {k j : ℕ}
    (fr : Fin64 r) (fP : Fin64 P) (fS : Fin64 S)
    (hra : |val r| ≤ 1 / 128) (hPa : |val P| ≤ 102 / 100) (hSa : |val S| ≤ 94)
    (hS0 : k = 0 → j = 0 → val S = 0) :
    let y := if fma then fma64M m r P S else add64M m S (mul64M m r P)
    Fin64 y ∧
      |val y - (val S + val r * val P)| ≤
        (if k = 0 ∧ j = 0 then 2 / 2 ^ 52 * |val r| + 1 / 2 ^ 59 else 1 / 2 ^ 44) ∧
      (val r = 0 → val S = 0 → val y = 0) := by
  intro y
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have h2η : 2 * η ≤ 1 / 2 ^ 60 := by have := η_le; linarith only [this]
  have hrP_a : |val r * val P| ≤ 1 / 120 := by have := pm hra hPa; linarith only [this]
  cases fma
  · simp only [y, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fm, em⟩ := mulM_err m fr fP (hrP_a.trans (by norm_num))
    rw [h2u] at em
    have hma : |val (mul64M m r P)| ≤ 1 / 100 := by
      have := abs_le_of_sub em; linarith only [this, hrP_a, h2η]
    obtain ⟨fa, ea⟩ := addM_err m fS fm (by
      have := abs_add_le (val S) (val (mul64M m r P)); linarith only [this, hSa, hma])
    rw [h2u] at ea
    refine ⟨fa, ?_, ?_⟩
    · split_ifs with hkj
      · have hS0' := hS0 hkj.1 hkj.2
        have hadd0 : val (add64M m S (mul64M m r P)) = val (mul64M m r P) := by
          have := addM_exact m fS fm (by rw [hS0', zero_add]; exact hma.trans (by norm_num))
            (by rw [hS0', zero_add]; exact onGrid_val fm)
          rw [this.2, hS0', zero_add]
        rw [hadd0, hS0', zero_add]
        have h1 : |val r * val P| ≤ |val r| * (102 / 100) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hPa (abs_nonneg _)
        have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
        linarith only [em, h1', h2η, abs_nonneg (val r)]
      · have htri := abs_add_le (val S) (val (mul64M m r P))
        have eq1 : val (add64M m S (mul64M m r P)) - (val S + val r * val P) =
            (val (add64M m S (mul64M m r P)) - (val S + val (mul64M m r P))) +
            (val (mul64M m r P) - val r * val P) := by ring
        rw [eq1]; refine (abs_add_le _ _).trans ?_
        linarith only [ea, htri, hSa, hma, em, hrP_a, h2η]
    · intro hr0 hS0'
      have hm0 : val (mul64M m r P) = 0 := by
        have := mulM_exact m fr fP (hrP_a.trans (by norm_num)) (by rw [hr0, zero_mul]; exact onGrid_zero)
        rw [this.2, hr0, zero_mul]
      have := addM_exact m fS fm (by rw [hS0', hm0, add_zero, abs_zero]; positivity)
        (by rw [hS0', hm0, add_zero]; exact onGrid_zero)
      rw [this.2, hS0', hm0, add_zero]
  · simp only [y, ↓reduceIte]
    have hSrP : |val r * val P + val S| ≤ 95 := by
      have := abs_add_le (val r * val P) (val S); linarith only [this, hrP_a, hSa]
    obtain ⟨fa, ea⟩ := fmaM_err' m fr fP fS (le_2_1023' (by linarith only [hSrP]))
    rw [h2u] at ea
    refine ⟨fa, ?_, ?_⟩
    · rw [add_comm (val S) (val r * val P)]
      split_ifs with hkj
      · have hS0' := hS0 hkj.1 hkj.2
        rw [hS0', add_zero] at ea ⊢
        have h1 : |val r * val P| ≤ |val r| * (102 / 100) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hPa (abs_nonneg _)
        have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
        linarith only [ea, h1', h2η, abs_nonneg (val r)]
      · linarith only [ea, hSrP, h2η]
    · intro hr0 hS0'
      have := fmaM_exact' m fr fP fS (le_2_1023' (by linarith only [hSrP]))
        (by rw [hr0, hS0', zero_mul, add_zero]; exact onGrid_zero)
      rw [this.2, hr0, hS0', zero_mul, add_zero]

private theorem fastLog_combine {v mv inv lh r P S y : ℝ} {k j : ℕ}
    (hv_eq : v = mv * (2 : ℝ) ^ (k : ℤ)) (hmv_lo : 1 + (j : ℝ) / 128 ≤ mv)
    (hE : FastTabEntry inv lh j)
    (er : |r - (mv * inv - 1)| ≤ 3 / 2 ^ 52) (hr_j0 : j = 0 → r = mv - 1) (hra : |r| ≤ 1 / 128)
    (eP : |P - (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4)| ≤ 1 / 2 ^ 49)
    (eS : |S - ((k : ℝ) * Real.log 2 + lh)| ≤ 1 / 2 ^ 43) (hS0 : k = 0 → j = 0 → S = 0)
    (ey : |y - (S + r * P)| ≤ (if k = 0 ∧ j = 0 then 2 / 2 ^ 52 * |r| + 1 / 2 ^ 59 else 1 / 2 ^ 44))
    (hv_lo : 1 + 1 / 2 ^ 13 ≤ v) :
    |y - Real.log v| ≤ Real.log v / 2 ^ 29 := by
  have hmv_ge1 : 1 ≤ mv := by
    have : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
    linarith only [hmv_lo, this]
  have hlogv : Real.log v = (k : ℝ) * Real.log 2 + Real.log mv := by
    rw [hv_eq, Real.log_mul (by linarith only [hmv_ge1] : mv ≠ 0) (zpow_ne_zero _ (by norm_num)),
      Real.log_zpow, Int.cast_natCast]; ring
  have hrP_log : |r * P - Real.log (1 + r)| ≤ |r| / 2 ^ 30 + |r| / 2 ^ 49 := by
    have ht := log_poly4_err hra
    have eq1 : r * P - Real.log (1 + r) =
        r * (P - (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4)) -
        (Real.log (1 + r) - r * (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4)) := by ring
    rw [eq1]
    have h1 := abs_sub (r * (P - (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4)))
      (Real.log (1 + r) - r * (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4))
    have h2 : |r * (P - (1 - r / 2 + r ^ 2 / 3 - r ^ 3 / 4))| ≤ |r| * (1 / 2 ^ 49) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left eP (abs_nonneg _)
    linarith only [h1, h2, ht]
  by_cases hkj : k = 0 ∧ j = 0
  · obtain ⟨hk0, hj0⟩ := hkj
    have hS0' := hS0 hk0 hj0
    have hr0' := hr_j0 hj0
    have hmv_eq : mv = v := by
      have hz : (2 : ℝ) ^ (k : ℤ) = 1 := by rw [hk0]; exact zpow_zero 2
      rw [hv_eq, hz, mul_one]
    have hr_ge : 1 / 2 ^ 13 ≤ r := by linarith only [hr0', hmv_eq, hv_lo]
    have hr_pos : 0 < r := by linarith only [hr_ge]
    rw [ite_eq_left ⟨hk0, hj0⟩, hS0', zero_add] at ey
    have h1r : 1 + r = v := by linarith only [hr0', hmv_eq]
    rw [← h1r]
    have hlog_lo : r * (1 - 1 / 256) ≤ Real.log (1 + r) := by
      have ht := log_poly4_err hra
      have h1 := (abs_le.1 ht).1
      rw [abs_of_pos hr_pos] at h1 hra
      have hr2 : r ^ 2 ≤ r * (1 / 128) := by nlinarith only [hr_pos, hra]
      have hr3 : r ^ 3 ≤ r * (1 / 128) ^ 2 := by nlinarith only [hr_pos, hra, hr2]
      nlinarith only [h1, hr_pos, hra, hr2, hr3]
    have eq1 : y - Real.log (1 + r) = (y - r * P) + (r * P - Real.log (1 + r)) := by ring
    rw [eq1]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hr_pos] at ey hrP_log
    linarith only [ey, hrP_log, hlog_lo, hr_ge]
  · rw [ite_eq_right hkj] at ey
    have hlog_ge : 1 / 130 ≤ Real.log v := by
      by_cases hk0 : k = 0
      · have hj_ne : j ≠ 0 := fun h => hkj ⟨hk0, h⟩
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have hmv_ge : 1 + 1 / 128 ≤ mv := by linarith only [hmv_lo, hj1]
        have hv_ge : 1 + 1 / 128 ≤ v := by
          have hz : (2 : ℝ) ^ (k : ℤ) = 1 := by rw [hk0]; exact zpow_zero 2
          rw [hv_eq, hz, mul_one]; exact hmv_ge
        have hlb := (Mathri.Real.log_bounds (by linarith only [hv_ge] : (0 : ℝ) < v)).1
        have hinv : 1 / v ≤ 1 / (1 + 1 / 128) := one_div_le_one_div_of_le (by norm_num) hv_ge
        linarith only [hlb, hinv]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hmv_log0 : 0 ≤ Real.log mv := Real.log_nonneg hmv_ge1
        obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
        unfold Mathri.Real.ln2Lo at l1; push_cast at l1
        rw [hlogv]; nlinarith only [hk1, l1, hmv_log0]
    have hlog_mv : |lh + Real.log (1 + r) - Real.log mv| ≤ 1 / 2 ^ 47 := by
      by_cases hj0 : j = 0
      · obtain ⟨-, hlh0⟩ := hE.zero hj0
        rw [hlh0, zero_add, hr_j0 hj0, show 1 + (mv - 1) = mv by ring, sub_self, abs_zero]
        norm_num
      · obtain ⟨hinv_t, hlog_t⟩ := hE.pos hj0
        set tj : ℝ := 1 + (2 * (j : ℝ) + 1) / 256
        have htj_pos : 0 < tj := by positivity
        have hmv_pos : 0 < mv := by linarith only [hmv_ge1]
        have hinv_pos : 0 < inv := by linarith only [hE.it_lo]
        have hlog_id : Real.log mv = Real.log tj - Real.log (tj * inv) + Real.log (mv * inv) := by
          rw [Real.log_mul htj_pos.ne' hinv_pos.ne', Real.log_mul hmv_pos.ne' hinv_pos.ne']; ring
        have hlog_ti : |Real.log (tj * inv)| ≤ 2 / 2 ^ 52 := by
          have hti_lo : 1 / 2 ≤ tj * inv := by have := (abs_le.1 hinv_t).1; linarith only [this]
          have hb := Mathri.Real.log_bounds (by linarith only [hti_lo] : 0 < tj * inv)
          have h1 : (tj * inv - 1) / (tj * inv) ≤ Real.log (tj * inv) := by
            have : 1 - 1 / (tj * inv) = (tj * inv - 1) / (tj * inv) := by field_simp
            linarith only [hb.1, this]
          have hab := abs_le.1 hinv_t
          rw [abs_le]; constructor
          · have h2 : -(2 / 2 ^ 52) * (tj * inv) ≤ tj * inv - 1 := by nlinarith only [hab.1, hti_lo]
            rw [← le_div_iff₀ (by linarith only [hti_lo])] at h2; linarith only [h1, h2]
          · linarith only [hb.2, hab.2]
        have hlog_r_mi : |Real.log (1 + r) - Real.log (mv * inv)| ≤ 12 / 2 ^ 52 := by
          have h1r_pos : 1 / 2 ≤ 1 + r := by have := (abs_le.1 hra).1; linarith only [this]
          have hmi_lo : 1 / 2 ≤ mv * inv := by
            have h1 := (abs_le.1 hra).1; have h2 := (abs_le.1 er).2; linarith only [h1, h2]
          rw [← Real.log_div (by linarith only [h1r_pos]) (by linarith only [hmi_lo])]
          set q := (1 + r) / (mv * inv)
          have hq_err : |q - 1| ≤ 6 / 2 ^ 52 := by
            rw [show q - 1 = (r - (mv * inv - 1)) / (mv * inv) by simp only [q]; field_simp; ring]
            rw [abs_div, abs_of_pos (a := mv * inv) (by linarith only [hmi_lo]),
              div_le_iff₀ (by linarith only [hmi_lo])]
            linarith only [er, hmi_lo]
          have hq_lo : 1 / 2 ≤ q := by have := (abs_le.1 hq_err).1; linarith only [this]
          have hb := Mathri.Real.log_bounds (by linarith only [hq_lo] : 0 < q)
          have hab := abs_le.1 hq_err
          rw [abs_le]; constructor
          · have h1 : (q - 1) / q ≤ Real.log q := by
              have : 1 - 1 / q = (q - 1) / q := by field_simp
              linarith only [hb.1, this]
            have h2 : -(12 / 2 ^ 52) * q ≤ q - 1 := by nlinarith only [hab.1, hq_lo]
            rw [← le_div_iff₀ (by linarith only [hq_lo])] at h2; linarith only [h1, h2]
          · linarith only [hb.2, hab.2]
        have eq1 : lh + Real.log (1 + r) - Real.log mv =
            (lh - Real.log tj) + Real.log (tj * inv) + (Real.log (1 + r) - Real.log (mv * inv)) := by
          rw [hlog_id]; ring
        rw [eq1]; refine (abs_add3 _ _ _).trans ?_
        linarith only [hlog_t, hlog_ti, hlog_r_mi]
    have eq1 : y - Real.log v =
        (y - (S + r * P)) + (S - ((k : ℝ) * Real.log 2 + lh)) +
        (r * P - Real.log (1 + r)) + (lh + Real.log (1 + r) - Real.log mv) := by rw [hlogv]; ring
    rw [eq1]; refine (abs_add4 _ _ _ _).trans ?_
    have hrP_log' : |r * P - Real.log (1 + r)| ≤ 1 / 2 ^ 37 + 1 / 2 ^ 56 := by linarith only [hrP_log, hra]
    linarith only [ey, eS, hrP_log', hlog_mv, hlog_ge]

/-! ## Main theorem: `fastLogM_spec` -/

theorem fastLogM_spec (fma : Bool) (m : Mode) {T : List (BitVec 64)} (hT : fastTabOK T = true)
    {v : Binary64} (fv : Fin64 v) (hv1 : 1 ≤ val v) (hv2 : val v ≤ 2 ^ 130) :
    Fin64 (fastLogM fma m T v) ∧
      (val v = 1 → val (fastLogM fma m T v) = 0) ∧
      (1 + 1 / 2 ^ 13 ≤ val v →
        |val (fastLogM fma m T v) - Real.log (val v)| ≤ Real.log (val v) / 2 ^ 29) ∧
      val (fastLogM fma m T v) ≤ 100 := by
  obtain ⟨hTlen, hTab⟩ := fastTabOK_spec hT
  obtain ⟨hk_le, hj_lt, hk_bv, fmv, hv_eq, hmv_lo, hmv_hi⟩ := fast_decomp fv hv1 hv2
  set w := ExecFloat.Binary.toNatBits v
  set vb := BitVec.ofNat 64 w
  set k := w / 2 ^ 52 - 1023
  set j := (w / 2 ^ 45) % 128
  set mv : Binary64 := ExecFloat.Binary.ofNatBits ((vb &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat
  obtain ⟨finv, flh, hE⟩ := hTab j hj_lt
  set inv : Binary64 := ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat
  set lh : Binary64 := ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat
  have hinv_eq : ExecFloat.Binary.ofNatBits
      (T.getD (((((vb >>> 45) &&& 127#64) <<< 1).setWidth 32).toNat % T.length) 0).toNat = inv := by
    rw [hTlen, fast_j2_nat]
  have hlh_eq : ExecFloat.Binary.ofNatBits
      (T.getD ((((((vb >>> 45) &&& 127#64) <<< 1) + 1#64).setWidth 32).toNat % T.length) 0).toNat = lh := by
    rw [hTlen, fast_j2_1_nat]
  set kd := cvt64M m ((vb >>> 52) - 1023#64)
  obtain ⟨fkd, vkd⟩ := cvt64M_small m (a := (vb >>> 52) - 1023#64) (by omega)
  rw [hk_bv] at vkd
  obtain ⟨fr, er, hr_j0, hra⟩ := fastRed_spec fma m fmv finv hj_lt hE hmv_lo hmv_hi
  set r := if fma then fma64M m mv inv (fd64 wFastMOne) else sub64M m (mul64M m mv inv) (fd64 wFastOne)
  obtain ⟨fP, eP⟩ := fastPoly_spec fma m fr (hra.trans (by norm_num))
  set P := if fma then
      fma64M m (mul64M m r r) (fma64M m r (fd64 wFastC4) (fd64 wFastC3))
        (fma64M m r (fd64 wFastC2) (fd64 wFastOne))
    else
      add64M m (add64M m (fd64 wFastOne) (mul64M m r (fd64 wFastC2)))
        (mul64M m (mul64M m r r) (add64M m (fd64 wFastC3) (mul64M m r (fd64 wFastC4))))
  have hPa : |val P| ≤ 102 / 100 := by
    have hr2 : |val r ^ 2| ≤ (1 / 128) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hra 2
    have hr3 : |val r ^ 3| ≤ (1 / 128) ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hra 3
    have h1 := abs_le.1 hra; have h2 := abs_le.1 hr2; have h3 := abs_le.1 hr3
    have hPex : |1 - val r / 2 + val r ^ 2 / 3 - val r ^ 3 / 4| ≤ 101 / 100 := by
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3]
    have := abs_le_of_sub eP; linarith only [this, hPex]
  obtain ⟨fS, eS, hS0, hSa⟩ := fastSum_spec fma m fkd flh vkd hk_le hE
  set S := if fma then fma64M m kd (fd64 wFastLn2) lh else add64M m (mul64M m kd (fd64 wFastLn2)) lh
  obtain ⟨fy, ey, hy0⟩ := fastFinal_spec fma m fr fP fS hra hPa hSa hS0
  have hdef : fastLogM fma m T v = if fma then fma64M m r P S else add64M m S (mul64M m r P) := by
    dsimp only [fastLogM]
    rw [hinv_eq, hlh_eq]
    cases fma <;> simp only [r, P, S, kd, mv, vb, w, Bool.false_eq_true, ↓reduceIte]
  rw [hdef]
  have hmv_ge1 : 1 ≤ val mv := by
    have : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
    linarith only [hmv_lo, this]
  refine ⟨fy, ?_, fun hv_lo => fastLog_combine hv_eq hmv_lo hE er hr_j0 hra eP eS hS0 ey hv_lo, ?_⟩
  · intro hv_one
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k : ℤ) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℤ) := (zpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (k : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      nlinarith only [hv_eq, hv_one, hmv_ge1, h1]
    have hmv1 : val mv = 1 := by
      have hz : (2 : ℝ) ^ (k : ℤ) = 1 := by rw [hk0]; exact zpow_zero 2
      rw [hv_one, hz, mul_one] at hv_eq; exact hv_eq.symm
    have hj0 : j = 0 := by
      by_contra hne
      have : (1 : ℝ) / 128 ≤ (j : ℝ) / 128 := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
        linarith only [this]
      linarith only [hmv_lo, hmv1, this]
    exact hy0 (by rw [hr_j0 hj0, hmv1, sub_self]) (hS0 hk0 hj0)
  · have hrP_a : |val r * val P| ≤ 1 / 120 := by have := pm hra hPa; linarith only [this]
    have hey1 : |val (if fma then fma64M m r P S else add64M m S (mul64M m r P)) -
        (val S + val r * val P)| ≤ 1 := by
      by_cases hkj : k = 0 ∧ j = 0
      · rw [ite_eq_left hkj] at ey; linarith only [ey, hra]
      · rw [ite_eq_right hkj] at ey; linarith only [ey]
    have h1 := abs_le_of_sub hey1
    have h2 := abs_add_le (val S) (val r * val P)
    have h3 := (abs_le.1 h1).2
    linarith only [h3, h2, hSa, hrP_a]

end Mathri.Asinh
