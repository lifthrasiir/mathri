/-
The fast path of the binary64 `log_p20` (`Mathri.Log.lnFast`, FMA) in any rounding mode: within `2^-36·|log x|` of
`log x` for a normal `x ≤ 1/2` (`lnM_spec`), which is enough for a binary32 program that stays in the caller's mode, and
half the operations of the any-mode binary64 `log`.
-/
module

public import Mathri.Log.F64.P20.Data
public import Mathri.Log.F64.PnKer
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.Log2.P1.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `lnFast` with the constants of `log_p20` in the mode `m`. -/
def lnM (m : Mode) (x : Binary64) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd9
  let kk := u >>> 52
  let iw := u >>> 43
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat : Binary64)
  let w := fma64M m z (l64Tab F64.PnTab.R iw) (d64 wMOne64)
  let w2 := mul64M m w w
  let q := fma64M m w (d64 0x3fd55556084a58b1) (d64 0xbfe0000064a9d16f)
  let kf := sub64M m (ExecFloat.Binary.ofNatBits (kk + 0x4330000000000000#64).toNat) (d64 0x4330000000000400)
  let s := fma64M m kf (d64 0x3fe62e42fefa39ef) (l64Tab F64.PnTab.T iw)
  fma64M m w2 q (add64M m s w)

/-- `lnM` as a program, on `[x, …]`. -/
def lnMIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x = 2^kk * z, z near 1; iw = table index") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "u" (.iadd (v# 0) (.word wAdd9))
  (.let_ "kk" (.shr (v# 0) 52)
  (.let_ "iw" (.shr (v# 1) 43)
  (.note (.rem "w = z*R[iw] - 1, small; q the polynomial in w after its first term") <|
   .let_ "w" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
      (l64TabIR F64.PnTab.R (v# 0)) (.f64 wMOne64))
  (.let_ "w2" (.mul64 (v# 0) (v# 0))
  (.let_ "q" (.fma64 (v# 1) (.f64 0x3fd55556084a58b1) (.f64 0xbfe0000064a9d16f))
  (.note (.rem "s = kk * log(2) - log(R[iw]); the result is s + w + w^2*q") <|
   .let_ "s" (.fma64 (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64)))
      (.f64 0x4330000000000400)) (.f64 0x3fe62e42fefa39ef) (l64TabIR F64.PnTab.T (v# 3)))
  (.fma64 (v# 2) (v# 1) (.add64 (v# 0) (v# 3))))))))))

theorem lnMIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    lnMIR.evalM m pool (.cons x ρ) = lnM m x := by
  simp only [lnMIR, l64TabIR, Exp.evalM, Env.get]
  rfl

/-- One rounding, from `rm_fma`. -/
private theorem rel {e z B : ℝ} (h : |e - z| ≤ 2 * u * |z| + 2 * η) (hB : |z| ≤ B) :
    |e - z| ≤ 1 / 2 ^ 52 * B + 1 / 2 ^ 200 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  rw [hu] at h
  linarith only [h, hB, hη]

section
variable (m : Mode) {a b c : Binary64} {A B C : ℝ}

private theorem fmaL (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hC : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 64) : Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (val a * val b + val c)| ≤ 2 * u * |val a * val b + val c| + 2 * η ∧
      |val (fma64M m a b c)| ≤ 2 * (A * B + C) + 1 := rm_fma m ha hb hc hA hB hC h

private theorem mulL (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (h : A * B ≤ 2 ^ 64) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - val a * val b| ≤ 2 * u * |val a * val b| + 2 * η ∧
      |val (mul64M m a b)| ≤ 2 * (A * B) + 1 := rm_mul m ha hb hA hB h

private theorem addL (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (h : A + B ≤ 2 ^ 64) :
    Fin64 (add64M m a b) ∧ |val (add64M m a b) - (val a + val b)| ≤ 2 * u * |val a + val b| + 2 * η ∧
      |val (add64M m a b)| ≤ 2 * (A + B) + 1 := rm_add m ha hb hA hB h

end

private theorem poly_eq {w c1 c2 L B : ℝ} (h1 : c1 = ((-4503601316221295 / 9007199254740992 : ℚ) : ℝ))
    (h2 : c2 = ((6004802505562289 / 18014398509481984 : ℚ) : ℝ))
    (h : |w * (((1 : ℚ) : ℝ) + w * (((-4503601316221295 / 9007199254740992 : ℚ) : ℝ) +
      w * (((6004802505562289 / 18014398509481984 : ℚ) : ℝ) + w * 0))) - L| ≤
        ((1089 / 17179869184000 : ℚ) : ℝ) * B) :
    |w * (1 + w * (w * c2 + c1)) - L| ≤ 1089 / 17179869184000 * B := by
  rw [← h1, ← h2] at h
  have e : ((1089 / 17179869184000 : ℚ) : ℝ) = 1089 / 17179869184000 := by norm_num
  rw [e, Rat.cast_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

/-- The errors together. -/
private theorem total {y w w2 q s a ws Q K k c t r φ : ℝ} (hk1 : 1 ≤ K) (hk : |k| = K)
    (hw : |w| ≤ 1 / 1000) (hq : |q - Q| ≤ 1 / 2 ^ 50) (hQ : |Q| ≤ 1)
    (e2 : |w2 - w * w| ≤ 1 / 2 ^ 60) (es : |s - (k * c + t)| ≤ 1 / 2 ^ 44 * K)
    (ea : |a - (s + w)| ≤ 1 / 2 ^ 44 * K) (ey : |y - (w2 * q + a)| ≤ 1 / 2 ^ 44 * K)
    (hc : |c - Real.log 2| ≤ 1 / 2 ^ 53) (ht : |t + Real.log r| ≤ 1 / 2 ^ 61) (hφ : φ ≤ 1 / 2 ^ 33)
    (hP : |w * (1 + w * Q) - Real.log (1 + w)| ≤ φ * |w|)
    (hl : |Real.log (1 + ws) - Real.log (1 + w)| ≤ 1 / 2 ^ 58) :
    |y - (k * Real.log 2 - Real.log r + Real.log (1 + ws))| ≤ 1 / 2 ^ 38 * K := by
  have h1 : |w2 * q - w * w * Q| ≤ 1 / 2 ^ 48 := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * (q - Q) + (w2 - w * w) * Q + w * w * (q - Q) := by ring
    have a1 := mul_le_mul e2 hq (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul e2 hQ (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul (mul_le_mul hw hw (abs_nonneg _) (by positivity)) hq (abs_nonneg _) (by positivity)
    rw [← abs_mul] at a1 a2
    rw [← abs_mul, ← abs_mul] at a3
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    norm_num at a1 a2 a3 ⊢; linarith only [a1, a2, a3]
  have h2 : |k * c - k * Real.log 2| ≤ 1 / 2 ^ 53 * K := by
    rw [← mul_sub, abs_mul, hk, mul_comm]; exact mul_le_mul_of_nonneg_right hc (by linarith only [hk1])
  have h3 : φ * |w| ≤ 1 / 2 ^ 42 := (mul_le_mul hφ hw (abs_nonneg _) (by positivity)).trans (by norm_num)
  have h4 := hP.trans h3
  clear hP h3 hq hQ e2 hφ hw hk
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith only [hk1, es.1, es.2, ea.1, ea.2, ey.1, ey.2, ht.1, ht.2, hl.1, hl.2, h1.1, h1.2,
    h2.1, h2.2, h4.1, h4.2]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem lnM_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x ≤ 1 / 2) :
    Fin64 (lnM m x) ∧ |val (lnM m x) - Real.log (val x)| ≤ 1 / 2 ^ 36 * |Real.log (val x)| := by
  have hI := F64.P20.Data.inst
  obtain ⟨fC, vC⟩ := of_decodes (w := 0x3fe62e42fefa39ef) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0xbfe0000064a9d16f) (q := -4503601316221295 / 9007199254740992) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fd55556084a58b1) (q := 6004802505562289 / 18014398509481984) (by decide +kernel)
  obtain ⟨fm1, vm1⟩ := of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  obtain ⟨fk, vk⟩ := of_decodes (w := 0x4330000000000400) (q := 2 ^ 52 + 1024) (by decide +kernel)
  push_cast at vC v1 v2 vm1 vk
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  have hcL : |val (d64 0x3fe62e42fefa39ef) - Real.log 2| ≤ 1 / 2 ^ 53 := by
    have hb := hI.base
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := lfNear_spec hb.1.1.1.1.1.1.2 hI.hL (a := -Real.log 2)
      ⟨by push_cast; linarith only [m2], by push_cast; linarith only [m1]⟩
    push_cast at this
    rw [mul_one, ← sub_eq_add_neg] at this
    rw [vC]; exact this.trans (by norm_num)
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := ln_red hx hn
  obtain ⟨hRl, hTl, hT⟩ := lnTab_spec (R := F64.PnTab.R) (T := F64.PnTab.T) hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, htb, hln, hzr⟩ := lnEntry_spec hE hI.hL
  have hTab : ∀ T : List (BitVec 64), T.length = 512 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 43) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold lnM
  simp only []
  rw [hTab _ hRl, hTab _ hTl, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff9 at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff9 at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have hzlo : (zLo9 j : ℝ) ≤ wordAbs zw := by
    unfold zLo9; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff9 + j * 2 ^ 43) zw with h | h
    · exact (wordAbs_lt (by unfold wOff9; omega) h).le
    · rw [show zw = wOff9 + j * 2 ^ 43 by omega]
  have hzhi : wordAbs zw ≤ (zHi9 j : ℝ) := by
    unfold zHi9; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  generalize wordAbs zw = z at *
  obtain ⟨hwsb, -⟩ := hzr z hzlo hzhi
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `kf`
  have hkf : Fin64 (sub64M m (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) + 0x4330000000000000#64).toNat)
        (d64 0x4330000000000400)) ∧ val (sub64M m (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) + 0x4330000000000000#64).toNat)
        (d64 0x4330000000000400)) = (((q : ℤ) - 1024 : ℤ) : ℝ) := by
    have hw : (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) + 0x4330000000000000#64).toNat =
        0x4330000000000000 + q := by
      rw [BitVec.toNat_add, hkk, show (0x4330000000000000#64).toNat = 0x4330000000000000 from rfl]; omega
    have hlt : 0x4330000000000000 + q < 2 ^ 63 := by omega
    have hf : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (0x4330000000000000 + q) : Binary64) =
        0x4330000000000000 + q := ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
    have fq : Fin64 (ExecFloat.Binary.ofNatBits (0x4330000000000000 + q) : Binary64) :=
      (fin_iff_word64 _).2 (by rw [hf]; omega)
    have vq' : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + q) : Binary64) = 2 ^ 52 + q := by
      rw [val_word fq (by rw [hf]; omega), hf, ite_eq_left hlt, one_mul, Nat.mod_eq_of_lt hlt]
      unfold wordAbs
      rw [show (0x4330000000000000 + q) / 2 ^ 52 = 1075 by omega,
        show (0x4330000000000000 + q) % 2 ^ 52 = q by omega]
      push_cast; norm_num
    rw [hw]
    have e : val (ExecFloat.Binary.ofNatBits (0x4330000000000000 + q) : Binary64) - val (d64 0x4330000000000400) =
        (((q : ℤ) - 1024 : ℤ) : ℝ) := by rw [vq', vk]; push_cast; ring
    have hi : |(q : ℤ) - 1024| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    have := subM_exact m fq fk (by
        rw [e, ← Int.cast_abs]
        refine le_trans (b := ((1024 : ℤ) : ℝ)) (by exact_mod_cast hi) ?_
        rw [show ((1024 : ℤ) : ℝ) = 2 ^ (10 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      (by rw [e]; exact onGrid_int _ (by omega))
    rw [e] at this; exact this
  generalize sub64M m (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52) + 0x4330000000000000#64).toNat)
        (d64 0x4330000000000400) = kf at hkf ⊢
  obtain ⟨hkf, hkv⟩ := hkf
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hkb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : k ≠ 0 := fun h0 => by
      rw [h0, zpow_zero, mul_one] at hzx
      rw [hzx] at hz7; norm_num at hz7 h1; linarith only [hz7, h1]
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
  have hlog := ln_log_size hz7 hz141 hzx hk1
  have hdecm := lq_decomp (L := 1) hz0 hr0 (k := k) hzx
  simp only [div_one] at hdecm
  -- `w`
  have cb : |val (d64 0x3fe62e42fefa39ef)| ≤ 1 := by rw [vC, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fw, ew, -⟩ := fmaL m fZ fR fm1 (A := 2) (B := 2 ^ 20) (C := 1) (by rw [vZ, abs_of_pos hz0]; linarith only [hz141])
    (by
      rw [vR, abs_of_pos hr0]
      have := (abs_le.1 hwsb).2
      have h3 := mul_le_mul_of_nonneg_right hz7 hr0.le
      norm_num at this h3 ⊢; linarith only [this, h3]) (by rw [vm1]; norm_num) (by norm_num)
  rw [vZ, vR, vm1, ← sub_eq_add_neg] at ew
  replace ew := rel ew hwsb
  generalize fma64M m (ExecFloat.Binary.ofNatBits zw) (ExecFloat.Binary.ofNatBits (F64.PnTab.R.getD j 0).toNat)
    (d64 wMOne64) = w at fw ew ⊢
  have ew' : |val w - (z * r - 1)| ≤ 1 / 2 ^ 60 := by
    refine ew.trans ?_; norm_num
  have hwb : |val w| ≤ 1 / 1000 := by
    have := abs_le_of_sub ew'
    norm_num at this hwsb ⊢; linarith only [this, hwsb]
  -- `w2`, `q`
  obtain ⟨fw2, ew2, bw2⟩ := mulL m fw fw hwb hwb (by norm_num)
  replace ew2 := rel ew2 (B := 1 / 1000 * (1 / 1000)) (by
    rw [abs_mul]; exact mul_le_mul hwb hwb (abs_nonneg _) (by norm_num))
  obtain ⟨fq, eq, bq⟩ := fmaL m fw f2 f1 hwb (B := 1) (C := 1) (by rw [v2, abs_of_pos (by norm_num)]; norm_num)
    (by rw [v1, abs_of_neg (by norm_num)]; norm_num) (by norm_num)
  have hQ : |val w * val (d64 0x3fd55556084a58b1) + val (d64 0xbfe0000064a9d16f)| ≤ 1 := by
    rw [v1, v2]; obtain ⟨a, b⟩ := abs_le.1 hwb
    norm_num at a b ⊢; rw [abs_le]; constructor <;> linarith only [a, b]
  replace eq := rel eq hQ
  -- `s`
  have hsb : |(k : ℝ) * val (d64 0x3fe62e42fefa39ef) + t| ≤ 2 * |(k : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left cb (abs_nonneg (k : ℝ))
    linarith only [this, htb, hk1]
  obtain ⟨fs, es, bs⟩ := fmaL m hkf fC fT (A := 1024) (B := 1) (C := 1) (by rw [hkv]; exact hkb) cb
    (by rw [vT]; exact htb) (by norm_num)
  rw [hkv, vT] at es
  replace es := rel es hsb
  generalize fma64M m kf (d64 0x3fe62e42fefa39ef) (ExecFloat.Binary.ofNatBits (F64.PnTab.T.getD j 0).toNat) = s
    at fs es bs ⊢
  have bs' : |val s| ≤ 3 * |(k : ℝ)| := by
    have := abs_le_of_sub es
    norm_num at this; linarith only [this, hsb, hk1]
  -- `a`, `y`
  obtain ⟨fa, ea, ba⟩ := addL m fs fw bs hwb (by norm_num)
  have hab : |val s + val w| ≤ 4 * |(k : ℝ)| := by
    refine (abs_add_le _ _).trans ?_; linarith only [bs', hwb, hk1]
  replace ea := rel ea hab
  obtain ⟨fy, ey, -⟩ := fmaL m fw2 fq fa bw2 bq ba (by norm_num)
  generalize add64M m s w = a at fa ea ba ey fy ⊢
  generalize mul64M m w w = w2 at fw2 ew2 bw2 ey fy ⊢
  generalize fma64M m w (d64 0x3fd55556084a58b1) (d64 0xbfe0000064a9d16f) = qq at fq eq bq ey fy ⊢
  refine ⟨fy, ?_⟩
  have hyb : |val w2 * val qq + val a| ≤ 64 * |(k : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a1 := mul_le_mul bw2 bq (abs_nonneg _) (by norm_num)
    have a2 := abs_le_of_sub ea
    norm_num at a1 a2; linarith only [a1, a2, hab, hk1]
  replace ey := rel ey hyb
  -- the real part
  have hP := hI.poly (val w) hwb
  simp only [F64.P20.Data.Q, lrq2, List.map_cons, List.map_nil, hornR, div_one] at hP
  have hl := log_one_add_sub (a := z * r - 1) (b := val w) (W := 1 / 500) (hwsb.trans (by norm_num))
    (hwb.trans (by norm_num)) (by norm_num)
  have := total (k := k) (c := val (d64 0x3fe62e42fefa39ef)) (t := t) (r := r) (φ := 1089 / 17179869184000) hk1 rfl hwb
    (eq.trans (by norm_num)) hQ (ew2.trans (by norm_num)) (es.trans (by norm_num; linarith only [hk1]))
    (ea.trans (by norm_num; linarith only [hk1])) (ey.trans (by norm_num; linarith only [hk1])) hcL
    (by
      rw [mul_one] at hln
      refine hln.trans ((div_le_div_of_nonneg_right htb (by positivity)).trans (by norm_num)))
    (by norm_num) (poly_eq (by rw [v1]; norm_num) (by rw [v2]; norm_num) hP)
    (by
      refine hl.trans ?_
      rw [abs_sub_comm] at ew'
      rw [div_le_iff₀ (by norm_num)]; norm_num at ew' ⊢; linarith only [ew'])
  have e : Real.log (val x) = (k : ℝ) * Real.log 2 - Real.log r + Real.log (1 + (z * r - 1)) := by rw [hdecm]; ring
  rw [← e] at this
  refine this.trans ?_
  norm_num at hlog ⊢; linarith only [hlog, hk1]

end Mathri.Special.F32
