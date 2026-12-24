/-
The core of the interval binary64 `compoundn_in` (`cniMagW`): its word encloses `(1 + x)^n` unless
it fails (`cniMagW_in`), and it does not fail on Liouville's ranges (`cniMag_nfL`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Compoundn.F64.IN.Fn
public import Mathri.Compoundn.F64.CR.LinAcc
public import Mathri.Compoundn.F64.CR.Far
public import Mathri.Compoundn.F64.CR.Mid
public import Mathri.F64.EndsW
import Mathri.Compoundn.F64.Core
import Mathri.Compoundn.F64.P0.Spec
import Mathri.Pow.F64.IN.CoreB
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Split
import Mathri.Rootn.F64.IN.PowEq
import Mathri.Real.Log2
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.Exp2.F64.Spec

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK)
open Mathri.Exp2 (E64Words E64Inst)

set_option exponentiation.threshold 2000

/-! ## The exact check on a word -/

private theorem peEW_toNat (w : BitVec 64) : (peEW w).toNat = max (w.toNat / 2 ^ 52) 1 + 3021 := by
  have hs : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  unfold peEW
  split_ifs with h
  · rw [decide_eq_true_iff, hs] at h
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl,
      show (3021#64).toNat = 3021 from rfl]; omega
  · rw [decide_eq_true_iff, hs] at h
    rw [BitVec.toNat_add, show (3021#64).toNat = 3021 from rfl, hs]; omega

/-- The word `z` as `gM·2^(gE - 4096)`, in `powEqIR`'s range. -/
private theorem z_spec {z : BitVec 64} (h1 : 1 ≤ z.toNat) (h2 : z.toNat < 0x7ff0000000000000) :
    0 < (peMW z).toNat ∧ (peMW z).toNat < 2 ^ 55 ∧ 2096 ≤ (peEW z).toNat ∧
      (peEW z).toNat ≤ 6096 ∧
      ((peMW z).toNat : ℝ) * (2 : ℝ) ^ (((peEW z).toNat : ℤ) - 4096) = wordVal z.toNat := by
  have hm := peMW_toNat (w := z) (by omega)
  have he := peEW_toNat z
  have hf : z.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  refine ⟨?_, ?_, by omega, by omega, ?_⟩
  · rw [hm]; split_ifs <;> omega
  · rw [hm]; split_ifs <;> omega
  have e : ∀ a : ℕ, ((a + 3021 : ℕ) : ℤ) - 4096 = (a : ℤ) - 1075 := fun a => by
    push_cast; ring
  rw [wordVal_pe (w := z.toNat) (by omega), hm, he, e]

/-- `powEqIR` on the word `z` decides `B^n = z`, for a positive `B`. -/
private theorem eqZ_iff (pool : ℕ → Binary32) {B : Binary64} (hB : Fin64 B) (hpos : 0 < val B)
    {n z : BitVec 64} (hn : n ≠ 0) (h1 : 1 ≤ z.toNat) (h2 : z.toNat < 0x7ff0000000000000) :
    (cnEqZ pool (powEqIR _) (word64 B) n z = true ↔ val B ^ n.toInt = wordVal z.toNat) ∧
      (cnEqZ0 pool (powEqIR _) (word64 B) n z = true ↔ val B ^ n.toInt = wordVal z.toNat) := by
  obtain ⟨m0, m1, e0, e1, hval⟩ := z_spec h1 h2
  have hw : (word64 B).toNat = ExecFloat.Binary.toNatBits B := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 B)]
  have hs : ExecFloat.Binary.toNatBits B < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign B hB).2.1 (not_lt.1 hc)
    linarith only [this, hpos]
  have hz : ExecFloat.Binary.toNatBits B ≠ 0 := by
    intro e
    have := (val_word_sign B hB).2.2.2 (by omega)
    linarith only [this, hpos]
  have hn' : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hev := powEqIR_eval (Γ := [.u64, .u64, .u64, .u64]) pool
    (.cons (word64 B) (.cons n (.cons (peMW z) (.cons (peEW z) .nil))))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [hw]; exact hs) (by rw [hw]; exact hz) m0 m1 e0 e1
  have hspec := powEqM_spec hB hpos hn' m0 m1 (((peEW z).toNat : ℤ) - 4096)
  rw [hval] at hspec
  unfold cnEqZ cnEqZ0
  rw [hev, hw, ← hspec]
  rw [decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h
  · exact ⟨iff_of_true rfl h, iff_of_true (by decide) h⟩
  · exact ⟨iff_of_false (by decide) h, iff_of_false (by decide) h⟩

/-- A word comparison on `th` with a failure flag. -/
private theorem pcBodyInFails_false {E : E64Words} {acF : Bool} {th tl : Binary64} (fth : Fin64 th)
    (h : -1076 < val th → val th < 1025 → acF = false) :
    pcBodyInFails nf E acF th tl = false := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, -, -⟩ := pcConst_spec
  unfold pcBodyInFails
  by_cases c1 : decide (th < d64 w1025) = true
  · by_cases c2 : decide (d64 wM1076 < th) = true
    · have a1 : val th < 1025 := by
        have := (lt_dec fth fa).1 c1; rwa [va] at this
      have a2 : -1076 < val th := by
        have := (lt_dec fb fth).1 c2; rwa [vb] at this
      rw [h a2 a1]
      simp
    · simp [c2]
  · simp [c1]

/-! ## The accurate path -/

section
variable (pool : ℕ → Binary32)

/-- The interval accurate path of `compoundn_in`. -/
def cnAccInP (D : PAccData) : Exp [.u64, .u64, .u64, .u64, .u64] .u64 := cnAccInIR D _

/-- The accurate word program computes `cnAccInW`. -/
theorem cniAccF_eq {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {x : Binary64} {n : BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    cncAccF pool (cnAccInP D) x n =
      ow (cnAccInW D (ExecFloat.Binary.toNatBits x)
        (word64 (Mathri.Log1p.log1pT x).1).toNat (word64 (Mathri.Log1p.log1pT x).2).toNat
        (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)).toNat n.toNat) := by
  have hx := hp.1
  have h1 := hp.2.1
  have hP := cn_log_pre hI hDL hRn hx h1 hx52
  have h := cnAccInIR_eval (pool := pool) (D := D) (hL := hLin) (hD := hD)
    (hI := hI) (hDL := hDL) (hRn := hRn)
    (Γ := [.u64, .u64, .u64, .u64, .u64])
    (ρ := .cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2)
      (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1)) (.cons n .nil)))))
    (h0 := Lin.word_cons_zero _ _) (h1 := by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (h2 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h3 := by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero])
    (h4 := by
      rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_succ,
        Lin.word_cons_zero])
    (hp := hp) (hw := cn_words hx h1) (hP := hP)
  exact h

/-- What the core needs of the accurate word program of `compoundn_in`: `cnAccIn_spec`'s two
cases, for its word. -/
def CnAccIN (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) : Prop :=
  ∀ (x : Binary64) (n : BitVec 64), CnPre x n → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
    let w := (cncAccF pool acc x n).toNat
    (w < 2 ^ 63 → InN64 w ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → w - 2 ^ 63 < 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64)| <
          (1 + val x) ^ n.toInt / 2 ^ 248)

/-- The facts on the accurate word that both `cniAc_ok` and `cniMag_nfL` use. -/
private theorem cniAc_facts {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    (hacc : CnAccIN pool acc) {x : Binary64} {n : BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ∃ w, cncAccF pool acc x n = ow w ∧ (ow w).toNat = w ∧
      (w < 2 ^ 63 → InN64 w ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → w - 2 ^ 63 < 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - wordVal (w - 2 ^ 63)| < (1 + val x) ^ n.toInt / 2 ^ 248) := by
  obtain ⟨s1, s2⟩ := hacc x n hp hx52
  refine ⟨_, (BitVec.eq_of_toNat_eq (ow_toNat (BitVec.isLt _))).symm, ow_toNat (BitVec.isLt _), s1,
      fun h => ?_⟩
  obtain ⟨g1, g2⟩ := s2 h
  rw [(val_nat_word g1).2] at g2
  exact ⟨g1, g2⟩

/-- **The accurate path encloses `(1 + x)^n`** where it does not fail. -/
private theorem cniAc_ok
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccIN pool acc) {x : Binary64} {n :
        BitVec 64} (hp : CnPre x n)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hf : cniAcFails pool acc (powEqIR _) x n = false) :
    InN64 (cniAcW pool acc (powEqIR _) x n).toNat ((1 + val x) ^ n.toInt) := by
  obtain ⟨w, hA, how, s1, s2⟩ := cniAc_facts pool hacc hp hx52
  have hx := hp.1
  have h1 := hp.2.1
  obtain ⟨fX, fT, hsum, hX⟩ := xt_spec hx h1 hx52
  unfold cniAcFails at hf
  unfold cniAcW
  rw [hA] at hf ⊢
  dsimp only at hf ⊢
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  have hR0 : 0 < R := zpow_pos (by linarith only [h1]) _
  have htop : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases hlt : w < 2 ^ 63
  · rw [ite_eq_right (by rw [how, htop, decide_eq_true_iff]; omega), how]
    exact s1 hlt
  have hge := not_lt.1 hlt
  obtain ⟨g1, g2⟩ := s2 hge
  set m := w - 2 ^ 63 with hm
  have hv0 : 0 < wordVal m := by
    by_contra hc
    have h2 := (abs_lt.1 g2).2
    have h3 : R / 2 ^ 248 ≤ R / 2 :=
      div_le_div_of_nonneg_left hR0.le (by norm_num) (by norm_num)
    linarith only [h2, h3, hR0, not_lt.1 hc]
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    rw [this] at hv0
    have : wordVal 0 = 0 := by unfold wordVal; norm_num
    linarith only [hv0, this]
  have hu : (ow w &&& 0x7fffffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, how, htop, Nat.and_two_pow_sub_one_eq_mod]; omega
  set z := ow w &&& 0x7fffffffffffffff#64 with hzdef
  obtain ⟨fz, vz⟩ := val_nat_word g1
  rw [ite_eq_left (by rw [how, htop, decide_eq_true_iff]; omega)]
  by_cases hT : (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64 ∧
      cnEqZ0 pool (powEqIR _) (word64 (Mathri.Log1p.log1pT x).1) n z = true
  · rw [ite_eq_left ⟨decide_eq_true hT.1, hT.2⟩, how]
    have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by
      have h0 : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 % 2 ^ 63 = 0 := by
        rw [← ax_toNatD, hT.1]; rfl
      exact (val_word_sign _ fT).2.2.2 h0
    have hXv : val (Mathri.Log1p.log1pT x).1 = 1 + val x := by linarith only [hsum, hT0]
    have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hX
    have hG := (eqZ_iff pool fX hXpos hp.2.2.2.1 (z := z) (by omega) (by omega)).2.1 hT.2
    rw [hXv, ← hR, hu] at hG
    have e : w = m + 2 ^ 63 := by omega
    rw [e]
    exact inN_exact g1 (by rw [vz, hG])
  rw [ite_eq_right (by intro h; exact hT ⟨of_decide_eq_true h.1, h.2⟩)]
  have hTF : (decide ((word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64) &&
      cnEqZ0 pool (powEqIR _) (word64 (Mathri.Log1p.log1pT x).1) n z) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    exact hT h
  have hxF : (decide ((word64 x).toNat < (0x8000000000000000#64).toNat) &&
      cnEqZ pool (powEqIR _) (word64 x) n z) = true := by
    have htop' : decide ((0x7fffffffffffffff#64).toNat < (ow w).toNat) = true := by
      rw [how, htop, decide_eq_true_iff]; omega
    rw [htop', hTF, Bool.not_false, Bool.true_and, Bool.true_and, Bool.not_eq_false'] at hf
    exact hf
  rw [Bool.and_eq_true, decide_eq_true_iff] at hxF
  obtain ⟨hxs, hxe⟩ := hxF
  rw [ite_eq_left ⟨decide_eq_true hxs, hxe⟩]
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hxpos : 0 < val x := by
    have h0 := (val_word_sign x hx).1 (by rw [← hxw]; exact hxs)
    have h2 := (val_word_sign x hx).2.2.1 (by omega)
    exact lt_of_le_of_ne h0 (Ne.symm h2)
  have hG := (eqZ_iff pool hx hxpos hp.2.2.2.1 (z := z) (by omega) (by omega)).1.1 hxe
  rw [hu] at hG
  have hn0 : n.toInt ≠ 0 := fun h => hp.2.2.2.1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hside := cn_side hxpos hn0
  have hsgn : n.toNat < (0x8000000000000000#64).toNat ↔ 0 < n.toInt := by
    have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    have := n.isLt
    rw [h8]
    rw [BitVec.toInt_eq_toNat_cond] at hn0 ⊢
    split_ifs at hn0 ⊢ <;> omega
  by_cases hs : n.toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true hs), hu]
    have h2 := hside.1 (hsgn.1 hs)
    rw [hG] at h2
    have h3 := near_up g1 h2 (lt_of_le_of_lt (le_abs_self _) g2)
    refine inN_step g1 (by rw [vz]; exact h2) ?_
    rcases h3 with h3 | h3
    · exact Or.inl h3
    by_cases h4 : m + 1 = 0x7ff0000000000000
    · exact Or.inl h4
    exact Or.inr (by rw [(val_nat_word (w := m + 1) (by omega)).2]; exact h3)
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hs)]
    have h3 : n.toInt < 0 := lt_of_le_of_ne (not_lt.1 fun h => hs (hsgn.2 h)) hn0
    have h2 := hside.2 h3
    rw [hG] at h2
    have e : (z - 1#64).toNat = m - 1 := by
      rw [BitVec.toNat_sub, hu, show (1#64).toNat = 1 from rfl]; omega
    have g2' : wordVal m - R < R / 2 ^ 248 := by
      rw [abs_sub_comm] at g2
      exact lt_of_le_of_lt (le_abs_self _) g2
    have h4 := near_dn hm1 (by omega) h2 g2'
    rw [e]
    have e1 : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hm2 : m - 1 < 0x7ff0000000000000 := lt_of_le_of_lt (Nat.sub_le m 1) g1
    refine inN_step (L := m - 1) hm2
      (by rw [(val_nat_word hm2).2]; exact h4) (Or.inr ?_)
    rw [e1, vz]; exact h2

/-! ## The core -/

/-- The word of `(1 + x)^1` from `log1pT`'s pair. -/
private theorem cniOne_ok {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hx52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    InN64 (cniOneW x).toNat (1 + val x) := by
  obtain ⟨fX, fT, hsum, hX⟩ := xt_spec hx h1 hx52
  have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hX
  have hXs : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign _ fX).2.1 (not_lt.1 hc)
    linarith only [this, hXpos]
  set v := ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 with hv
  have hvi : v < 0x7ff0000000000000 := by
    have := word_fin fX
    rw [← hv, Nat.mod_eq_of_lt hXs] at this
    exact this
  have hXv : val (Mathri.Log1p.log1pT x).1 = wordVal v := by rw [val_eq_wordVal fX hXs, ← hv]
  have hv1 : 1 ≤ v := by
    by_contra hc
    have e : v = 0 := by omega
    have : wordVal 0 = 0 := by unfold wordVal; norm_num
    rw [e, this] at hXv
    linarith only [hXpos, hXv]
  have hw : (word64 (Mathri.Log1p.log1pT x).1).toNat = v := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have hTw : (word64 (Mathri.Log1p.log1pT x).2).toNat =
      ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  obtain ⟨fv, vv⟩ := val_nat_word hvi
  have hside := log1pT_side hx h1 hx52 (v := v) hv.symm hvi
  unfold cniOneW
  dsimp only
  by_cases hT : (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64
  · rw [ite_eq_left (decide_eq_true hT)]
    have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by
      have h0 : ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 % 2 ^ 63 = 0 := by
        rw [← ax_toNatD, hT]; rfl
      exact (val_word_sign _ fT).2.2.2 h0
    have e : (word64 (Mathri.Log1p.log1pT x).1 ||| 0x8000000000000000#64).toNat = v + 2 ^ 63 := by
      rw [BitVec.toNat_or, hw, show (0x8000000000000000#64).toNat = 2 ^ 63 * 1 from rfl,
        Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : v < 2 ^ 63)]
      omega
    rw [e]
    exact inN_exact hvi (by rw [vv, ← hXv]; linarith only [hsum, hT0])
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hT)]
  have hT0 : val (Mathri.Log1p.log1pT x).2 ≠ 0 := by
    refine (val_word_sign _ fT).2.2.1 fun h => hT ?_
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNatD, h]; rfl
  have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  by_cases hs : (word64 (Mathri.Log1p.log1pT x).2).toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left (decide_eq_true hs), hw]
    rw [h8, hTw] at hs
    have hTp : 0 < val (Mathri.Log1p.log1pT x).2 :=
      lt_of_le_of_ne ((val_word_sign _ fT).1 hs) (Ne.symm hT0)
    refine inN_step hvi (by rw [vv, ← hXv]; linarith only [hsum, hTp]) ?_
    rcases hside.1 with h | h
    · exact Or.inl h
    by_cases h4 : v + 1 = 0x7ff0000000000000
    · exact Or.inl h4
    exact Or.inr (by rw [(val_nat_word (w := v + 1) (by omega)).2]; exact h)
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hs)]
    rw [h8, hTw] at hs
    have hTn : val (Mathri.Log1p.log1pT x).2 < 0 :=
      lt_of_le_of_ne ((val_word_sign _ fT).2.1 (not_lt.1 hs)) hT0
    have e : (word64 (Mathri.Log1p.log1pT x).1 - 1#64).toNat = v - 1 := by
      rw [BitVec.toNat_sub, hw, show (1#64).toNat = 1 from rfl]; omega
    have e1 : v - 1 + 1 = v := by omega
    rw [e]
    refine inN_step (L := v - 1) (by omega)
      (by rw [(val_nat_word (w := v - 1) (by omega)).2]; exact hside.2 hv1) (Or.inr ?_)
    rw [e1, vv, ← hXv]; linarith only [hsum, hTn]

/-- The tiny rule's two words: `[1, 1+]` and `[1-, 1]`. -/
private theorem cniTiny_ok {x : Binary64} (hx : Fin64 x) (hx0 : val x ≠ 0)
    (hxs : |val x| < 1 / 2 ^ 126) {n : BitVec 64} (hn : n ≠ 0) :
    InN64 (if decide ((word64 x ^^^ n) >>> 63 = 0#64) then 0x3ff0000000000000#64 else
        0x3fefffffffffffff#64 : BitVec 64).toNat ((1 + val x) ^ n.toInt) := by
  have hNat : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have a := BitVec.toInt_lt (x := n)
    have b := BitVec.le_toInt n
    have : |n.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> norm_num at * <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have h1 : 0 < 1 + val x := by
    have := (abs_lt.1 hxs).1
    have h2 : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 := by norm_num
    linarith only [this, h2]
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  set X : ℝ := (n.toInt : ℝ) * Real.logb 2 (1 + val x) with hXd
  have er : (2 : ℝ) ^ X = R := by rw [hXd, ← pd_rpow h1, Real.rpow_intCast]
  have hX : |X| < 1 / 2 ^ 56 := by
    have hlg := Mathri.Real.abs_logb2_one_add_le (w := val x) (hxs.le.trans (by norm_num))
    rw [hXd, abs_mul]
    have h2 := mul_le_mul hNat (hlg.trans (mul_le_mul_of_nonneg_left hxs.le (by norm_num)))
      (abs_nonneg _) (by positivity)
    have h3 : (2 : ℝ) ^ 63 * (1449 / 1000 * (1 / 2 ^ 126)) < 1 / 2 ^ 56 := by norm_num
    linarith only [h2, h3]
  have hb := abs_le.1 (Mathri.Exp2.two_rpow_tiny hX)
  rw [er] at hb
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hsx : ExecFloat.Binary.toNatBits x < 2 ^ 63 ↔ 0 < val x := by
    constructor
    · intro h
      exact lt_of_le_of_ne ((val_word_sign x hx).1 h) (Ne.symm hx0)
    · intro h
      by_contra hc
      have := (val_word_sign x hx).2.1 (not_lt.1 hc)
      linarith only [this, h]
  have hsn : n.toNat < 2 ^ 63 ↔ 0 < n.toInt := by
    have := n.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hn0 ⊢
    split_ifs at hn0 ⊢ <;> omega
  have hsign : ((word64 x ^^^ n) >>> 63 = 0#64) ↔
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ↔ n.toNat < 2 ^ 63) := by
    have hxl := (word64 x).isLt
    have hnl := n.isLt
    have e : ((word64 x ^^^ n) >>> 63).toNat =
        ((word64 x).toNat ^^^ n.toNat) / 2 ^ 63 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_xor, Nat.shiftRight_eq_div_pow]
    rw [Nat.xor_div_two_pow] at e
    have a : (word64 x).toNat / 2 ^ 63 < 2 := by omega
    have b : n.toNat / 2 ^ 63 < 2 := by omega
    have c : ((word64 x ^^^ n) >>> 63 = 0#64) ↔
        (word64 x).toNat / 2 ^ 63 = n.toNat / 2 ^ 63 := by
      have key : ∀ p q : ℕ, p < 2 → q < 2 → (p ^^^ q = 0 ↔ p = q) := by
        intro p q hp hq
        interval_cases p <;> interval_cases q <;> decide
      rw [← key _ _ a b, ← e]
      exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
    rw [c, ← hxw]
    constructor
    · intro h; omega
    · intro h; omega
  have v1 : wordVal 0x3ff0000000000000 = 1 := by unfold wordVal wordAbs; norm_num
  have vn : wordVal 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordVal wordAbs; norm_num
  have vp : wordVal 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordVal wordAbs; norm_num
  have hdir : (1 < R ↔ (0 < val x ↔ 0 < n.toInt)) ∧ R ≠ 1 := by
    have hlg : (0 < Real.logb 2 (1 + val x) ↔ 0 < val x) ∧ Real.logb 2 (1 + val x) ≠ 0 := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · have a := Real.logb_neg (by norm_num : (1 : ℝ) < 2) h1 (by linarith only [h])
        exact ⟨iff_of_false (not_lt.2 a.le) (not_lt.2 h.le), a.ne⟩
      · have a := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith only [h] : 1 < 1 + val x)
        exact ⟨iff_of_true a h, a.ne'⟩
    have hX0 : X ≠ 0 := mul_ne_zero (by exact_mod_cast hn0) hlg.2
    have hpos : 0 < X ↔ (0 < val x ↔ 0 < n.toInt) := by
      rw [hXd, mul_pos_iff]
      have c1 : (0 : ℝ) < (n.toInt : ℝ) ↔ 0 < n.toInt := by exact_mod_cast Iff.rfl
      have c2 : (n.toInt : ℝ) < 0 ↔ ¬ 0 < n.toInt := by
        have : (n.toInt : ℝ) < 0 ↔ n.toInt < 0 := by exact_mod_cast Iff.rfl
        rw [this]; omega
      have c3 : Real.logb 2 (1 + val x) < 0 ↔ ¬ 0 < val x := by
        rw [← hlg.1]
        exact ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h) hlg.2⟩
      rw [c1, c2, c3, hlg.1]
      by_cases p : 0 < val x <;> by_cases q : 0 < n.toInt <;> simp [p, q]
    constructor
    · rw [← er, Real.one_lt_rpow_iff_of_pos (by norm_num), ← hpos]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · norm_num at h
      · intro h; exact Or.inl ⟨by norm_num, h⟩
    · rw [← er]
      intro h
      have := congrArg (Real.logb 2) h
      rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_one] at this
      exact hX0 this
  have h56 : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 53 := by norm_num
  have h57 : (1 : ℝ) / 2 ^ 55 < 1 / 2 ^ 52 := by norm_num
  by_cases hs : (word64 x ^^^ n) >>> 63 = 0#64
  · rw [ite_eq_left (decide_eq_true hs)]
    have hgt : 1 < R := hdir.1.2 (by rw [← hsx, ← hsn]; exact hsign.1 hs)
    refine inN_step (L := 0x3ff0000000000000) (by norm_num) ?_ (Or.inr ?_)
    · rw [(val_nat_word (by norm_num)).2, v1]; exact hgt
    · rw [(val_nat_word (by norm_num)).2, vn]; linarith only [hb.2, h57]
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hs)]
    have hlt : R < 1 := by
      have : ¬ 1 < R := fun h => hs (hsign.2 (by rw [hsx, hsn]; exact hdir.1.1 h))
      exact lt_of_le_of_ne (not_lt.1 this) hdir.2
    refine inN_step (L := 0x3fefffffffffffff) (by norm_num) ?_ (Or.inr ?_)
    · rw [(val_nat_word (by norm_num)).2, vp]; linarith only [hb.1, h56]
    · rw [(val_nat_word (by norm_num)).2, v1]; exact hlt

/-- **The core's word encloses `(1 + x)^n`** unless it fails. -/
theorem cniMagW_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccIN pool acc) {x : Binary64} {n :
        BitVec 64} (hd : CompoundnDom64 x n)
    (hf : cniMagFails nf L E (cniAcFails pool acc (powEqIR _)) x n = false) :
    InN64 (cniMagW nf L E (cniAcW pool acc (powEqIR _)) x n).toNat
        ((1 + val x) ^ n.toInt) := by
  obtain ⟨hx, h1, hx0, hn⟩ := hd
  have hx1 : 0 < 1 + val x := by linarith only [h1]
  have er : (2 : ℝ) ^ ((n.toInt : ℝ) * Mathri.Log2p1.log2p1R (val x)) = (1 + val x) ^ n.toInt := by
    rw [Mathri.Log2p1.log2p1R, ← pd_rpow hx1, Real.rpow_intCast]
  unfold cniMagW
  unfold cniMagFails at hf
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
    exact cniTiny_ok hx hx0 (small_of_word hx ht) hn
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)] at hf
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
    have e1 : n.toInt = 1 := by rw [hn1]; rfl
    rw [e1, zpow_one]
    exact cniOne_ok hx h1 hx52
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)] at hf
  have htiny : ¬ (absW x).toNat < wTiny := by
    have h2 : (absW x).toNat = (word64 x &&& 0x7fffffffffffffff#64).toNat := rfl
    have h3 : wTiny < wTiny126 := by unfold wTiny wTiny126; norm_num
    omega
  have hP := Mathri.Compoundn.cnHL_pair hL nf hx h1 htiny
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
  rw [hs] at hcr
  rw [← er]
  have eth : cnTh nf L x (cvt64F n) (pnNl n) =
      gTh (cnHL nf L x).1 (cvt64F n) (pnNl n) := rfl
  have etl : cnTl nf L x (cvt64F n) (pnNl n) =
      gTl nf (cnHL nf L x).1 (cnHL nf L x).2 (cvt64F n) (pnNl n) := rfl
  rw [eth, etl] at hf ⊢
  refine pcBodyIn_inB hE fth hcr (fun hth => ?_) (fun a b hF => ?_) hf
  · obtain ⟨-, ftl, htl, het⟩ := gt (nf := nf) hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl
      hrel (hth.trans (by norm_num))
    rw [hs] at het
    exact ⟨ftl, htl.trans (by norm_num), het.trans (by
      have : (1 : ℝ) / 2 ^ 80 ≤ 1 / 2 ^ 76 := by norm_num
      linarith only [this])⟩
  · have hX : |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100 := by
      rw [Mathri.Log2p1.log2p1R] at hcr
      set th := val (gTh (cnHL nf L x).1 (cvt64F n) (pnNl n))
      have h3 : |th| ≤ 1076 := abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
      obtain ⟨h5, h6⟩ := abs_le.1 hcr
      have h7 : (1 : ℝ) / 2 ^ 90 ≤ 1 := by norm_num
      have h4 : 1 / 2 ^ 40 * |th| ≤ 1 := by
        have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)
        have h8 : (1 : ℝ) / 2 ^ 40 * 1076 ≤ 1 := by norm_num
        linarith only [this, h8]
      rw [abs_le]; constructor <;> linarith only [a, b, h4, h5, h6, h7]
    have hp : CnPre x n := ⟨hx, h1, hbig, hn, hX⟩
    rw [er]
    exact cniAc_ok pool hacc hp hx52 hF

/-- **The core never fails on `CompoundnNF64`'s inputs.** -/
theorem cniMag_nfL {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words)
    {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64} (hacc : CnAccIN pool acc) {x : Binary64} {n :
        BitVec 64} (hd : CompoundnDom64 x n)
    (hn : n.toInt = 1 ∨ CnFarN (val x) n.toInt ∨ |val x| < 1 / 2 ^ 126) :
    cniMagFails nf L E (cniAcFails pool acc (powEqIR _)) x n = false := by
  obtain ⟨hx, h1, hx0, hnz⟩ := hd
  unfold cniMagFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · rw [ite_eq_left (decide_eq_true ht)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact ht)]
  by_cases hn1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true hn1)]
  rw [ite_eq_right (by rw [decide_eq_true_iff]; exact hn1)]
  obtain ⟨hbig, hx52⟩ := big_of_word hx ht
  have hfar : CnFarN (val x) n.toInt := by
    rcases hn with h | h | h
    · exact absurd (BitVec.eq_of_toInt_eq (y := 1#64) (by rw [h]; rfl)) hn1
    · exact h
    · exact absurd h (not_lt.2 hbig)
  have htiny : ¬ (absW x).toNat < wTiny := by
    have h2 : (absW x).toNat = (word64 x &&& 0x7fffffffffffffff#64).toNat := rfl
    have h3 : wTiny < wTiny126 := by unfold wTiny wTiny126; norm_num
    omega
  have hP := Mathri.Compoundn.cnHL_pair hL nf hx h1 htiny
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  obtain ⟨fth, hcr⟩ := gcrude hP fh fl (by rw [abs_le] at hnh ⊢; exact hnh) hnl hrel
  rw [hs] at hcr
  have eth : cnTh nf L x (cvt64F n) (pnNl n) =
      gTh (cnHL nf L x).1 (cvt64F n) (pnNl n) := rfl
  rw [eth]
  refine pcBodyInFails_false fth fun a b => ?_
  have hX : |(n.toInt : ℝ) * Real.logb 2 (1 + val x)| ≤ 1100 := by
    rw [Mathri.Log2p1.log2p1R] at hcr
    set th := val (gTh (cnHL nf L x).1 (cvt64F n) (pnNl n))
    have h3 : |th| ≤ 1076 := abs_le.2 ⟨by linarith only [a], by linarith only [b]⟩
    obtain ⟨h5, h6⟩ := abs_le.1 hcr
    have h7 : (1 : ℝ) / 2 ^ 90 ≤ 1 := by norm_num
    have h4 : 1 / 2 ^ 40 * |th| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 40)
      have h8 : (1 : ℝ) / 2 ^ 40 * 1076 ≤ 1 := by norm_num
      linarith only [this, h8]
    rw [abs_le]; constructor <;> linarith only [a, b, h4, h5, h6, h7]
  have hp : CnPre x n := ⟨hx, h1, hbig, hnz, hX⟩
  obtain ⟨w, hA, how, -, s2⟩ := cniAc_facts pool hacc hp hx52
  obtain ⟨fX, fT, hsum, hXlo⟩ := xt_spec hx h1 hx52
  unfold cniAcFails
  rw [hA]
  dsimp only
  set R : ℝ := (1 + val x) ^ n.toInt with hR
  have hR0 : 0 < R := zpow_pos (by linarith only [h1]) _
  have htop : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  by_cases hlt : w < 2 ^ 63
  · rw [show decide ((0x7fffffffffffffff#64).toNat < (ow w).toNat) = false by
      rw [how, htop, decide_eq_false_iff_not]; omega, Bool.false_and, Bool.false_and]
  obtain ⟨g1, g2⟩ := s2 (not_lt.1 hlt)
  set m := w - 2 ^ 63 with hm
  have hv0 : 0 < wordVal m := by
    by_contra hc
    have h2 := (abs_lt.1 g2).2
    have h3 : R / 2 ^ 248 ≤ R / 2 :=
      div_le_div_of_nonneg_left hR0.le (by norm_num) (by norm_num)
    linarith only [h2, h3, hR0, not_lt.1 hc]
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    rw [this] at hv0
    have : wordVal 0 = 0 := by unfold wordVal; norm_num
    linarith only [hv0, this]
  have hu : (ow w &&& 0x7fffffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, how, htop, Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨P, eb, hP53, -, -, -, hg⟩ := cell_repr (v := m) g1
  have g0 := hg 0 (by norm_num)
  rw [Nat.add_zero, Nat.add_zero, g54_two] at g0
  set z := ow w &&& 0x7fffffffffffffff#64 with hzdef
  -- the named word is an even point `2P·2^(eb - 1075)`, so an odd `Q` times a power of two
  obtain ⟨k, Q, hQ, hPQ⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * P)
    (fun h => by rw [h] at g0; simp at g0; linarith only [g0, hv0])
  have hQ54 : Q < 2 ^ 54 := by
    have hle : Q ≤ 2 * P := by
      rw [hPQ]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hQv : wordVal m = (Q : ℝ) * 2 ^ ((k : ℤ) + ((eb : ℤ) - 1075)) := by
    rw [g0, hPQ, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; ring
  have hfar' := cn_far (onGrid_val hx) h1 hbig hfar (Q := (Q : ℤ))
    (f := (k : ℤ) + ((eb : ℤ) - 1075)) (by rw [Nat.abs_cast]; exact_mod_cast hQ54)
    (by rw [Int.cast_natCast, ← hQv]; exact g2)
  rw [Int.cast_natCast, ← hQv] at hfar'
  rcases hfar' with h | ⟨hxpos, h⟩
  · have hT0 : val (Mathri.Log1p.log1pT x).2 = 0 := by
      have hn3 : n.toInt = -1 ∨ n.toInt = 2 ∨ n.toInt = -2 := by
        rcases hfar with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h.1)
      have eQ : 2 * (Q / 2) + 1 = Q := by obtain ⟨j, hj⟩ := hQ; omega
      exact cn_exact_T0 hx h1 hx52 hn3 (P := Q / 2) (by omega)
        (f := (k : ℤ) + ((eb : ℤ) - 1075)) (by rw [eQ, h, hQv])
    have hTw : (word64 (Mathri.Log1p.log1pT x).2 &&& 0x7fffffffffffffff#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [ax_toNatD]
      show _ = 0
      by_contra hc
      exact (val_word_sign _ fT).2.2.1 hc hT0
    have hXv : val (Mathri.Log1p.log1pT x).1 = 1 + val x := by linarith only [hsum, hT0]
    have hXpos : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by positivity) hXlo
    have hE := (eqZ_iff pool fX hXpos (z := z) hnz (by omega) (by omega)).2.2
      (by rw [hXv, ← hR, hu]; exact h)
    rw [hE, decide_eq_true hTw]
    simp
  · have hxs : (word64 x).toNat < (0x8000000000000000#64).toNat := by
      have h8 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
      rw [h8, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
      by_contra hc
      have := (val_word_sign x hx).2.1 (not_lt.1 hc)
      linarith only [this, hxpos]
    have hE := (eqZ_iff pool hx hxpos (z := z) hnz (by omega) (by omega)).1.2
      (by rw [hu]; exact h)
    rw [hE, decide_eq_true hxs]
    simp

end

end Mathri.Compoundn
