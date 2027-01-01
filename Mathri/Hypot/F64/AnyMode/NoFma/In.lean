/-
`inFn` of `…NoFma.InFn` keeps the interval promise of `hypot` in every rounding mode (`inFn_spec`,
`inAny`).
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.InFn
public import Mathri.Hypot.Promise
public import Mathri.Promise.AnyModeIn
import Mathri.F64.ModeEnds
import Mathri.IR.ModeIn
import Mathri.Hypot.F64.AnyMode.NoFma.IntSpec
import Mathri.Hypot.F64.AnyMode.NoFma.Kernel
import Mathri.Hypot.F64.AnyMode.NoFma.Spec
import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Hypot (IsInf64 HypotSpec64In HypotSpecEnds64)
open Mathri.Hypot.F64.AnyMode

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The integer program -/

private theorem anW_bits (x : Binary64) : (anW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  anW_toNat x

private theorem order (x y : Binary64) : (anLo x y).toNat ≤ (anHi x y).toNat ∧
    ((anHi x y = anW x ∧ anLo x y = anW y) ∨ (anHi x y = anW y ∧ anLo x y = anW x)) := by
  unfold anHi anLo
  split_ifs with c
  · exact ⟨c.le, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨not_lt.1 c, .inl ⟨rfl, rfl⟩⟩

/-- Where the larger word is finite, so are both, and the norm is that of the words' values. -/
private theorem finite_of {x y : Binary64} (h : (anHi x y).toNat < 2047 * 2 ^ 52) :
    Fin64 x ∧ Fin64 y ∧ Hypot.norm (val x) (val y) =
      Real.sqrt (wordVal (anHi x y).toNat ^ 2 + wordVal (anLo x y).toNat ^ 2) := by
  obtain ⟨k1, k4⟩ := order x y
  have k2 : (anW x).toNat ≤ (anHi x y).toNat ∧ (anW y).toNat ≤ (anHi x y).toNat := by
    rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> rw [e1, e2] at k1
    · exact ⟨le_rfl, k1⟩
    · exact ⟨k1, le_rfl⟩
  obtain ⟨fx, vx⟩ := anW_val (x := x) (by omega)
  obtain ⟨fy, vy⟩ := anW_val (x := y) (by omega)
  refine ⟨fx, fy, ?_⟩
  unfold Hypot.norm
  rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, vx, vy, sq_abs, sq_abs]
  rw [add_comm]

private theorem expo_toNat (w : BitVec 64) :
    (expo w).toNat = if w.toNat / 2 ^ 52 = 0 then 1 else w.toNat / 2 ^ 52 := by
  have h : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have z : w >>> 52 = 0#64 ↔ w.toNat / 2 ^ 52 = 0 := by
    rw [← BitVec.toNat_inj, h]; rfl
  have := w.isLt
  unfold expo
  rw [BitVec.toNat_add, h]
  split_ifs with a b b
  · show (_ + 1) % 2 ^ 64 = 1; omega
  · exact absurd (z.1 a) b
  · exact absurd (z.2 b) a
  · show (_ + 0) % 2 ^ 64 = _; omega

/-- The significand of a finite word, at the exponent `expo`. -/
private theorem sig_word {w : BitVec 64} (h : w.toNat < 2047 * 2 ^ 52) :
    ∃ m e : ℕ, expo w = BitVec.ofNat 64 e ∧ w - (expo w - 1#64) <<< 52 = BitVec.ofNat 64 m ∧
      1 ≤ e ∧ e ≤ 2046 ∧ m < 2 ^ 53 ∧ (2 ^ 52 ≤ m ∨ e = 1) ∧ w.toNat = (e - 1) * 2 ^ 52 + m := by
  set e := if w.toNat / 2 ^ 52 = 0 then 1 else w.toNat / 2 ^ 52 with he
  have eT : (expo w).toNat = e := expo_toNat w
  have e1 : 1 ≤ e := by rw [he]; split_ifs <;> omega
  have e2 : e ≤ 2046 := by rw [he]; split_ifs <;> omega
  have le : (e - 1) * 2 ^ 52 ≤ w.toNat := by
    rw [he]
    split_ifs
    · rw [Nat.sub_self, zero_mul]; exact Nat.zero_le _
    · exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
  have hE : expo w = BitVec.ofNat 64 e := by
    rw [← BitVec.toNat_inj, eT, BitVec.toNat_ofNat]; omega
  have sh : ((expo w - 1#64) <<< 52).toNat = (e - 1) * 2 ^ 52 := by
    have a : (expo w - 1#64).toNat = e - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [eT]; exact e1)), eT]; rfl
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, a, Nat.mod_eq_of_lt (by omega)]
  have m2 : w.toNat - (e - 1) * 2 ^ 52 < 2 ^ 53 := by rw [he]; split_ifs <;> omega
  refine ⟨w.toNat - (e - 1) * 2 ^ 52, e, hE, ?_, e1, e2, m2, ?_, by omega⟩
  · rw [← BitVec.toNat_inj, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [sh]; exact le)), sh,
      BitVec.toNat_ofNat]
    omega
  · rw [he]; split_ifs <;> omega

/-- The integer program encloses the norm of finite inputs. -/
private theorem intF_fin {x y : Binary64} (h : (anHi x y).toNat < 2047 * 2 ^ 52) :
    EnclX (intF x y).1 (intF x y).2 (Hypot.norm (val x) (val y)) := by
  obtain ⟨-, -, hN⟩ := finite_of h
  obtain ⟨k1, -⟩ := order x y
  rw [hN]
  unfold intF
  generalize anHi x y = wa at h k1 ⊢
  generalize anLo x y = wb at k1 ⊢
  have sub : (wa - wb).toNat = wa.toNat - wb.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 k1)
  rw [ite_eq_left (show wa.toNat < (0x7ff0000000000000#64).toNat from h), sub,
    show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl]
  split_ifs with far b0
  · have z : wb.toNat = 0 := by rw [b0]; rfl
    have f := far_enclX (wa := wa.toNat) (wb := wb.toNat) h (by omega)
    rw [ite_eq_left z, add_zero] at f
    rwa [BitVec.add_zero]
  · have z : wb.toNat ≠ 0 := fun e => b0 (by rw [← BitVec.toNat_inj, e]; rfl)
    have f := far_enclX (wa := wa.toNat) (wb := wb.toNat) h (by omega)
    rw [ite_eq_right z] at f
    have e : (wa + 1#64).toNat = wa.toNat + 1 := by
      rw [BitVec.toNat_add]; show (_ + 1) % 2 ^ 64 = _; omega
    rwa [e]
  · have hb : wb.toNat < 2047 * 2 ^ 52 := lt_of_le_of_lt k1 h
    obtain ⟨ma, ea, xa, sa, a1, a2, am, an, aw⟩ := sig_word h
    obtain ⟨mb, eb, xb, sb, b1, b2, bm, bn, bw⟩ := sig_word hb
    have eab : eb ≤ ea ∧ ea - eb ≤ 28 := by omega
    obtain ⟨d, hd⟩ : ∃ d, ea = eb + d := Nat.exists_eq_add_of_le eab.1
    have sE : (expo wa - expo wb) <<< 1 = BitVec.ofNat 64 (2 * d) := by
      rw [xa, xb, ← BitVec.toNat_inj]
      have p : (BitVec.ofNat 64 ea).toNat = ea := by rw [BitVec.toNat_ofNat]; omega
      have q : (BitVec.ofNat 64 eb).toNat = eb := by rw [BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [p, q]; exact eab.1)), p, q,
        BitVec.toNat_ofNat]
      omega
    have hba : mb ≤ ma * 2 ^ d := by
      rcases Nat.eq_zero_or_pos d with d0 | d0
      · rw [d0, pow_zero, mul_one]
        have : ea = eb := by omega
        rw [this] at aw
        omega
      · have h52 : 2 ^ 52 ≤ ma := by
          rcases an with an | an
          · exact an
          · omega
        have : 2 ≤ 2 ^ d := le_self_pow₀ one_le_two d0.ne'
        have := Nat.mul_le_mul h52 this
        omega
    have r := rootF_enclX (ma := ma) (mb := mb) (d := d) (ea := ea) am bm (by omega) a1 a2 hba an
    rw [sa, sb, sE, xa]
    have va : wordVal wa.toNat = (ma : ℝ) * 2 ^ ((ea : ℤ) - 1075) := by
      rw [aw]; exact wordVal_eq a1 am.le an
    have vb : wordVal wb.toNat = (mb : ℝ) / 2 ^ d * 2 ^ ((ea : ℤ) - 1075) := by
      rw [bw, wordVal_eq b1 bm.le bn, show (ea : ℤ) - 1075 = ((eb : ℤ) - 1075) + (d : ℤ) by
        rw [hd]; push_cast; ring, zpow_add₀ (by norm_num), zpow_natCast]
      field_simp
    rw [va, vb]
    exact r

private theorem inf_bits {z : Binary64} (hz : IsInf64 z) :
    ExecFloat.Binary.toNatBits z % 2 ^ 63 = 0x7ff0000000000000 := by
  rcases hz with rfl | rfl
  · unfold inf64; rw [bits_lt64 _ (by norm_num)]; norm_num
  · unfold ninf64; rw [bits_lt64 _ (by norm_num)]; norm_num

/-- The integer program keeps the promise. -/
private theorem intF_spec (x y : Binary64) :
    (Fin64 x → Fin64 y → EnclX (intF x y).1 (intF x y).2 (Hypot.norm (val x) (val y))) ∧
    (IsInf64 x ∨ IsInf64 y → (intF x y).1 = inf64 ∧ (intF x y).2 = inf64) ∧
    (ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true → ¬(IsInf64 x ∨ IsInf64 y) →
      ExecFloat.Binary.isNaN (intF x y).1 = true ∧ ExecFloat.Binary.isNaN (intF x y).2 = true) ∧
    (Fin64 x → Fin64 y → val x = 0 → val y = 0 → (intF x y).1 = zero64 ∧ (intF x y).2 = zero64) := by
  obtain ⟨k1, k4⟩ := order x y
  have finW : ∀ {z : Binary64}, Fin64 z → (anW z).toNat < 2047 * 2 ^ 52 := fun {z} f => by
    have := (fin_iff_word64 z).1 f
    rw [anW_bits]; omega
  have big : Fin64 x → Fin64 y → (anHi x y).toNat < 2047 * 2 ^ 52 := fun fx fy => by
    rcases k4 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [finW fx, finW fy]
  have both : ∀ {z : Binary64}, z = x ∨ z = y → (anW z).toNat ≤ (anHi x y).toNat := by
    intro z hz
    rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hz with rfl | rfl <;> rw [e1] <;>
      rw [e1, e2] at k1 <;> omega
  have either : ∀ w : BitVec 64, anW x = w ∨ anW y = w → anHi x y = w ∨ anLo x y = w := by
    intro w hw
    rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [hw, hw.symm]
  have infW : ∀ {z : Binary64}, IsInf64 z → anW z = 0x7ff0000000000000#64 := by
    intro z hz
    rw [← BitVec.toNat_inj, anW_bits, inf_bits hz]
    rfl
  have infOf : ∀ {z : Binary64}, anW z = 0x7ff0000000000000#64 → IsInf64 z := by
    intro z hz
    have h := congrArg BitVec.toNat hz
    rw [anW_bits, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at h
    have lt := toNatBits_lt64 z
    have : ExecFloat.Binary.toNatBits z = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits z = 0xfff0000000000000 := by omega
    rcases this with e | e
    · exact .inl (by rw [← ExecFloat.Binary.ofNatBits_toNatBits z, e]; rfl)
    · exact .inr (by rw [← ExecFloat.Binary.ofNatBits_toNatBits z, e]; rfl)
  refine ⟨fun fx fy => intF_fin (big fx fy), fun hi => ?_, fun hn ni => ?_, fun fx fy x0 y0 => ?_⟩
  · have e : anW x = 0x7ff0000000000000#64 ∨ anW y = 0x7ff0000000000000#64 := hi.imp infW infW
    have ge : ¬ (anHi x y).toNat < (0x7ff0000000000000#64).toNat := by
      rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
      rcases e with e | e
      · have := both (z := x) (.inl rfl); rw [e] at this; exact not_lt.2 this
      · have := both (z := y) (.inr rfl); rw [e] at this; exact not_lt.2 this
    unfold intF
    rw [ite_eq_right ge, ite_eq_left (either _ e)]
    exact ⟨rfl, rfl⟩
  · have nw : ∀ {z : Binary64}, ExecFloat.Binary.isNaN z = true → 0x7ff0000000000001 ≤ (anW z).toNat :=
      fun h => by rw [anW_bits]; exact sp64_nan_word h
    have ge : ¬ (anHi x y).toNat < (0x7ff0000000000000#64).toNat := by
      rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
      rcases hn with h | h
      · have := both (z := x) (.inl rfl); have := nw h; omega
      · have := both (z := y) (.inr rfl); have := nw h; omega
    have no : ¬ (anHi x y = 0x7ff0000000000000#64 ∨ anLo x y = 0x7ff0000000000000#64) := by
      intro h
      apply ni
      have : anW x = 0x7ff0000000000000#64 ∨ anW y = 0x7ff0000000000000#64 := by
        rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h
        exacts [h, h.symm]
      exact this.imp infOf infOf
    unfold intF
    rw [ite_eq_right ge, ite_eq_right no]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have zW : ∀ {z : Binary64}, Fin64 z → val z = 0 → anW z = 0#64 := by
      intro z fz z0
      rw [← BitVec.toNat_inj, anW_bits]
      by_contra h
      exact (val_word_sign z fz).2.2.1 h z0
    have a : anHi x y = 0#64 ∧ anLo x y = 0#64 := by
      rcases k4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, zW fx x0, zW fy y0] <;> exact ⟨rfl, rfl⟩
    have r : rootF 0#64 0#64 0#64 1#64 = (zero64, zero64) := by
      have l : ∀ k, sqrtLoop 0#64 0#64 k 0#64 0#64 = (0#64, 0#64) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => simp [sqrtLoop, pairW, ih]
      unfold rootF zero64
      simp [l]
    unfold intF
    rw [a.1, a.2, ite_eq_left (by decide), ite_eq_right (by decide),
      show expo 0#64 = 1#64 by decide, show (0#64 - (1#64 - 1#64) <<< 52) = 0#64 by decide,
      show (1#64 - 1#64) <<< 1 = 0#64 by decide, r]
    exact ⟨rfl, rfl⟩

/-! ## Scaling the ends back -/

/-- An enclosure of `N·2^n`, its ends multiplied by `2^-n`: one of `N`. -/
theorem enclX_scale (m : Mode) {lo hi ki : Binary64} {N : ℝ} {n : ℤ}
    (h : EnclX lo hi (N * 2 ^ n)) (fk : Fin64 ki) (vk : val ki = 2 ^ (-n))
    (N0 : 2 ^ (-962 : ℤ) ≤ N) (N1 : N ≤ 3 / 2 * 2 ^ (1022 : ℤ))
    (s1 : 1 / 2 ^ 400 ≤ N * 2 ^ n) (s2 : N * 2 ^ n ≤ 2 ^ 501) :
    Fin64 lo ∧ EnclX (ExecFloat.Binary.mul lo ki m) (ExecFloat.Binary.mul hi ki m) N := by
  set v := N * 2 ^ n with hv
  have Np : 0 < N := (two_zpow_pos _).trans_le N0
  have pn := two_zpow_pos (-n)
  have v0 : 0 < v := lt_of_lt_of_le (by positivity) s1
  have eN : v * 2 ^ (-n) = N := by
    rw [hv, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  have g1 : OnGrid ((2 : ℝ) ^ (-400 : ℤ)) := by
    simpa using onGrid_of_int 1 (-400) (by norm_num) (by norm_num)
  have g2 : OnGrid ((2 : ℝ) ^ (501 : ℤ)) := by
    simpa using onGrid_of_int 1 501 (by norm_num) (by norm_num)
  have g3 : OnGrid ((2 : ℝ) ^ (-962 : ℤ)) := by
    simpa using onGrid_of_int 1 (-962) (by norm_num) (by norm_num)
  have l400 : (2 : ℝ) ^ (-400 : ℤ) ≤ v := by
    rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by rw [zpow_neg, one_div]; norm_num]; exact s1
  have u501 : v ≤ (2 : ℝ) ^ (501 : ℤ) := by
    rw [show (2 : ℝ) ^ (501 : ℤ) = 2 ^ 501 from zpow_natCast 2 501]; exact s2
  have lt1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-962 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have side : ∀ (r : Model.IEEERoundingMode) {z : Binary64}, IsRound r v z →
      Fin64 (ExecFloat.Binary.mul z ki m) ∧ Fin64 z ∧
        val (ExecFloat.Binary.mul z ki m) = Model.roundAt fmt N r := by
    intro r z hz
    obtain ⟨a, b⟩ := roundAtM_between r g1 g2 l400 u501
    have p := (two_zpow_pos (-400)).trans_le a
    have key : |Model.roundAt fmt v r| ≤ maxR := by
      rw [abs_of_pos p]
      refine b.trans ?_
      rw [maxR]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) big_le_posMax
    unfold IsRound at hz
    rw [ite_eq_left key] at hz
    obtain ⟨fz, vz, -⟩ := hz
    have r1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
      rw [abs_of_pos v0]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) l400
    have r2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (-n)| := by
      rw [eN, abs_of_pos Np]; exact lt1022.trans N0
    have sc := roundAtM_mul_two_zpow r (v := v) (-n) r1 r2
    rw [eN] at sc
    have N2 : (2 : ℝ) ^ (-962 : ℤ) ≤ Model.roundAt fmt N r ∧
        Model.roundAt fmt N r ≤ 2 ^ (1023 : ℤ) := by
      have g4 : OnGrid ((2 : ℝ) ^ (1023 : ℤ)) := by
        simpa using onGrid_of_int 1 1023 (by norm_num) (by norm_num)
      refine roundAtM_between r g3 g4 N0 (N1.trans ?_)
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) by
        rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
      have := two_zpow_pos 1022
      generalize (2 : ℝ) ^ (1022 : ℤ) = T at this ⊢
      linarith only [this]
    have prod : val z * val ki = Model.roundAt fmt N r := by rw [vz, vk, ← sc]
    obtain ⟨f, w⟩ := mulM_spec m fz fk (by
      rw [prod, abs_of_pos ((two_zpow_pos _).trans_le N2.1)]; exact N2.2)
    refine ⟨f, fz, ?_⟩
    rw [w, prod]
    exact roundAtM_of_onGrid m (onGrid_roundAtM _ _)
  obtain ⟨fl, flo, vl⟩ := side .down (sel_spec (m := .down) (.inl rfl) h v0.ne')
  obtain ⟨fh, -, vh⟩ := side .up (sel_spec (m := .up) (.inr (.inl rfl)) h v0.ne')
  change Fin64 (ExecFloat.Binary.mul lo ki m) at fl
  change val (ExecFloat.Binary.mul lo ki m) = _ at vl
  change Fin64 (ExecFloat.Binary.mul hi ki m) at fh
  change val (ExecFloat.Binary.mul hi ki m) = _ at vh
  change Fin64 lo at flo
  refine ⟨flo, ?_⟩
  set L := ExecFloat.Binary.mul lo ki m
  set H := ExecFloat.Binary.mul hi ki m
  have pd := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) N
  have pu := round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) N
  have dle : Model.roundAt fmt N .down ≤ N := pd.2.1
  have leu : N ≤ Model.roundAt fmt N .up := pu.2.1
  have d0 : 0 < val L := by
    rw [vl]
    have g4 : OnGrid ((2 : ℝ) ^ (1023 : ℤ)) := by
      simpa using onGrid_of_int 1 1023 (by norm_num) (by norm_num)
    have N3 : N ≤ 2 ^ (1023 : ℤ) := by
      refine N1.trans ?_
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) by
        rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]]
      have := two_zpow_pos 1022
      generalize (2 : ℝ) ^ (1022 : ℤ) = T at this ⊢
      linarith only [this]
    exact (two_zpow_pos _).trans_le (roundAtM_between .down g3 g4 N0 N3).1
  have key : ∀ z : Binary64, Fin64 z → (val z ≤ N → val z ≤ val L) ∧ (N ≤ val z → val H ≤ val z) := by
    intro z fz
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have := Model.roundAt_mono fmt hz .down
      rwa [roundAtM_of_onGrid .down (onGrid_val fz), ← vl] at this
    · have := Model.roundAt_mono fmt hz .up
      rwa [roundAtM_of_onGrid .up (onGrid_val fz), ← vh] at this
  refine ⟨⟨.inr ⟨fl, vl ▸ dle⟩, .inr ⟨fh, vh ▸ leu⟩, fun z fz hl hg => ?_⟩, fun ne z fz e => ?_,
    fun _ _ e => absurd e d0.ne', fun hv _ _ => absurd hv (not_lt.2 Np.le)⟩
  · have a : val L < val z := by
      rcases hl with hl | ⟨-, hl⟩
      · exact absurd (hl ▸ fl) ninf_not_fin
      · exact hl
    have b : val z < val H := by
      rcases hg with hg | ⟨-, hg⟩
      · exact absurd (hg ▸ fh) pinf_not_fin
      · exact hg
    rcases le_total (val z) N with c | c
    · exact absurd ((key z fz).1 c) (not_le.2 a)
    · exact absurd ((key z fz).2 c) (not_le.2 b)
  · apply ne
    have a : val L = N := le_antisymm (vl ▸ dle) (e ▸ (key z fz).1 e.le)
    have b : val H = N := le_antisymm (e ▸ (key z fz).2 e.ge) (vh ▸ leu)
    have pL := val_word_sign L fl
    have pH := val_word_sign H fh
    have sL : ExecFloat.Binary.toNatBits L < 2 ^ 63 := by
      by_contra c; exact absurd (pL.2.1 (by omega)) (not_le.2 d0)
    have sH : ExecFloat.Binary.toNatBits H < 2 ^ 63 := by
      by_contra c; exact absurd (pH.2.1 (by omega)) (not_le.2 (by rw [b]; exact Np))
    have w : wordVal (ExecFloat.Binary.toNatBits L) = wordVal (ExecFloat.Binary.toNatBits H) := by
      rw [← val_eq_wordVal fl sL, ← val_eq_wordVal fh sH, a, b]
    have : ExecFloat.Binary.toNatBits L = ExecFloat.Binary.toNatBits H := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits L) (ExecFloat.Binary.toNatBits H) with
        c | c | c
      · exact absurd w (wordVal_lt c).ne
      · exact c
      · exact absurd w (wordVal_lt c).ne'
    rw [← ExecFloat.Binary.ofNatBits_toNatBits L, this, ExecFloat.Binary.ofNatBits_toNatBits]

/-! ## The whole program -/

private theorem not_inf {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) : ¬(IsInf64 x ∨ IsInf64 y) := by
  have h : ∀ {z : Binary64}, Fin64 z → ¬ IsInf64 z := fun {z} f hz => by
    have := (fin_iff_word64 z).1 f
    have := inf_bits hz
    omega
  exact fun c => c.elim (h fx) (h fy)

private theorem not_nan {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) :
    ¬(ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true) :=
  fun c => c.elim (fun h => sp64_nan_not_fin h fx) (fun h => sp64_nan_not_fin h fy)

/-- **`inFn` keeps the interval promise of `hypot` in every rounding mode.** -/
theorem inFn_spec (m : Mode) : HypotSpec64In (inFn.runM m) := by
  -- what each pair of inputs gets
  have main : ∀ x y : Binary64, inF m x y = intF x y ∨
      (Fin64 x ∧ Fin64 y ∧ 0 < Hypot.norm (val x) (val y) ∧
        EnclX (inF m x y).1 (inF m x y).2 (Hypot.norm (val x) (val y))) := by
    intro x y
    unfold inF inG
    by_cases hd : (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat
    swap
    · rw [ite_eq_right hd]; exact .inl rfl
    rw [ite_eq_left hd]
    by_cases hf : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat
    · rw [ite_eq_left hf]
      right
      obtain ⟨h1, h2, h3, fx, fy, hN⟩ := words hd
      have sub : (anHi x y - anLo x y).toNat = (anHi x y).toNat - (anLo x y).toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.2 h3)
      rw [sub, show (0x01bfffffffffffff#64).toNat = 28 * 2 ^ 52 - 1 from rfl] at hf
      have f := far_enclX (wa := (anHi x y).toNat) (wb := (anLo x y).toNat) (by omega) (by omega)
      have w0 : wordVal 0 = 0 := by unfold wordVal; norm_num
      have pos : 0 < Hypot.norm (val x) (val y) := by
        rw [hN]
        refine Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos ?_ 2) (sq_nonneg _))
        rw [← w0]; exact wordVal_lt (by omega)
      refine ⟨fx, fy, pos, ?_⟩
      rw [← hN] at f
      by_cases b0 : anLo x y = 0#64
      · have z : (anLo x y).toNat = 0 := by rw [b0]; rfl
        rw [ite_eq_left z, add_zero] at f
        rw [ite_eq_left b0, BitVec.add_zero]
        exact f
      · have z : (anLo x y).toNat ≠ 0 := fun e => b0 (by rw [← BitVec.toNat_inj, e]; rfl)
        have e : (anHi x y + 1#64).toNat = (anHi x y).toNat + 1 := by
          rw [BitVec.toNat_add]; show (_ + 1) % 2 ^ 64 = _; omega
        rw [ite_eq_right z] at f
        rw [ite_eq_right b0]
        change EnclX _ (ExecFloat.Binary.ofNatBits (anHi x y + 1#64).toNat) _
        rw [e]
        exact f
    · rw [ite_eq_right hf]
      obtain ⟨fx, fy, N0, N1, n, fh, fl, fk, vk, k1, k2, s1, s2⟩ :=
          near_spec anKerNf anKerNf_near m x y hd hf
      change Fin64 (scaled m (anHi x y) (anLo x y)).1 at fh
      change Fin64 (scaled m (anHi x y) (anLo x y)).2 at fl
      change |val (scaled m (anHi x y) (anLo x y)).1 + val (scaled m (anHi x y) (anLo x y)).2 -
        _| ≤ _ at k1
      change |val (scaled m (anHi x y) (anLo x y)).2| ≤ _ at k2
      have H := nearDD_of fh fl s1 s2 k1 k2
      set h := (scaled m (anHi x y) (anLo x y)).1
      set l := (scaled m (anHi x y) (anLo x y)).2
      by_cases ok : endsOKDD m (ExecFloat.Binary.mul h (ExecFloat.Binary.ofNatBits wAnE) m) h l
      · right
        have en : ∀ s, EnclX (endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l s).1
            (endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l s).2
            (Hypot.norm (val x) (val y) * 2 ^ n) := fun s => by
          unfold endsDD
          dsimp only
          rw [ite_eq_left ok]
          exact enclX_ends (endsDD_ok H ok)
        obtain ⟨flo, sc⟩ := enclX_scale m (en (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)) fk vk N0 N1 s1 s2
        refine ⟨fx, fy, (two_zpow_pos _).trans_le N0, ?_⟩
        unfold fastR
        rw [show (scaled m (anHi x y) (anLo x y)).1 = h from rfl,
          show (scaled m (anHi x y) (anLo x y)).2 = l from rfl, ite_eq_left]
        · exact sc
        · rw [word64_abs_toNat]
          have := (fin_iff_word64 _).1 flo
          have := toNatBits_lt64 (endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l
            (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
              ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)).1
          show _ < 0x7ff0000000000000
          omega
      · left
        have e : ∀ s, endsDD m (ExecFloat.Binary.ofNatBits wAnE) h l s = s := fun s => by
          unfold endsDD
          exact ite_eq_right ok
        unfold fastR
        rw [e, ite_eq_right]
        dsimp only
        have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat : Binary64)
            = 0x7ff8000000000000 := bits_lt64 _ (by norm_num)
        rw [this]
        decide
  have run : ∀ x y, inFn.runM m x y = inF m x y := inFn_runM m
  refine ⟨fun x y fx fy => ?_, ⟨fun x y hi => ?_, fun x y hn ni => ?_, fun x y fx fy x0 y0 => ?_⟩,
    ⟨fun x y hi => ?_, fun x y hn ni => ?_, fun x y fx fy x0 y0 => ?_⟩⟩
  all_goals simp only [run]
  · rcases main x y with e | ⟨-, -, -, h⟩
    · rw [e]; exact (intF_spec x y).1 fx fy
    · exact h
  all_goals rcases main x y with e | ⟨fx', fy', p, -⟩
  · rw [e]; exact ((intF_spec x y).2.1 hi).1
  · exact absurd hi (not_inf fx' fy')
  · rw [e]; exact ((intF_spec x y).2.2.1 hn ni).1
  · exact absurd hn (not_nan fx' fy')
  · rw [e]; exact ((intF_spec x y).2.2.2 fx fy x0 y0).1
  · rw [x0, y0] at p; simp [Hypot.norm] at p
  · rw [e]; exact ((intF_spec x y).2.1 hi).2
  · exact absurd hi (not_inf fx' fy')
  · rw [e]; exact ((intF_spec x y).2.2.1 hn ni).2
  · exact absurd hn (not_nan fx' fy')
  · rw [e]; exact ((intF_spec x y).2.2.2 fx fy x0 y0).2
  · rw [x0, y0] at p; simp [Hypot.norm] at p

/-- `inFn` in any rounding mode. -/
def inAny : AnyModeIn where
  F := Mathri.Hypot.hypotIn
  onRun f := HypotSpec64In f
  promise_iff f := by
    show HypotSpec64In f.run ↔ HypotSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Hypot.F64.AnyMode.NoFma.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Hypot.F64.AnyMode.NoFma.inFn_spec"

end Mathri.Hypot.F64.AnyMode.NoFma
