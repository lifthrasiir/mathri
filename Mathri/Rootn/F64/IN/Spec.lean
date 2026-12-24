/-
The promise of the interval binary64 `rootn_in` and its proof outline.

`rootn_in` may fail as `rootn_cr` does; a run that does not fail encloses `x^(1/n)` strictly
(`Mathri.F64.EnclX`, exact `[r, r]` when the root is a binary64), and no run with `-4 ≤ n ≤ 4`
fails (`RootnNF64`), with no axiom.

Steps:

    rtiMagW_in    the core's word is an enclosure word (`Mathri.F64.InN64`) unless it fails:
                  n = 1 exact; `pow_in`'s fast path (`Mathri.Pow.pcBodyIn_inB`); the accurate path
                  (`rtAccIn4_spec`): an enclosure, or a binary64 `z` within 2^-248 of the root whose
                  exact check (`powEqM_spec`) proves `z^n = |x|`
    rtiMag_nf     no failure for -4 ≤ n ≤ 4: `rtAccIn4_spec` (n = -4) or `rt_far54` makes the
                  named `z` the root, so the exact check holds
    rootnIN_spec  the shell (`rootnIRI`)
-/
module

public import Mathri.Rootn.F64.CR.AccMidNFSpec
public import Mathri.Rootn.F64.CR.AccMidSpec
public import Mathri.Rootn.F64.CR.Spec
public import Mathri.Rootn.F64.CR.Acc4
public import Mathri.Rootn.F64.IN.Fn
public import Mathri.Rootn.F64.IN.Shell
public import Mathri.F64.EndsW
import Mathri.Rootn.F64.CR.Words
import Mathri.Rootn.F64.Core
import Mathri.Rootn.F64.Shell
import Mathri.Pow.F64.CR.AccCall
import Mathri.Pow.F64.IN.CoreB
import Mathri.Pow.F64.IN.Shell
import Mathri.Pow.F64.P0.Spec
import Mathri.Atan2.F64.IN.GenSpec
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Rootn

open Mathri.Log2 (DdWords ddQOK l2TabOKG L64Words L64Inst L64AccData L64AccOK l64AccW)

variable {nf : Bool}

open Mathri.Pow Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst)

/-- **`rootn_in`'s run fails only where the core does, in its branch** (`rootnGF`). -/
theorem rootnIRI_fails {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magFl : BitVec 64 → BitVec 64 → Bool} (hf : PnMagFOK mag magFl) (x : Binary64)
        (n : BitVec 64) :
    (rootnIRI mag).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnGF magFl x n := by
  simp only [rootnIRI, rootnRestIRI, dupIR64, magIR64, Exp.failsP, Exp.evalP,
    Env.get, hf, Bool.false_or, Bool.or_false, ite_self]
  simp only [rootnGF, word64]
  split_ifs <;> rfl

/-! ## The core -/

/-- The integer significand and exponent words of `ax`. -/
private theorem rt_pe {ax : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (ha63 : ax.toNat < 2 ^ 63) :
    0 < (peMW ax).toNat ∧ (peMW ax).toNat < 2 ^ 55 ∧ 2096 ≤ (peEW ax).toNat ∧
      (peEW ax).toNat ≤ 6096 ∧
      val (ofW64 ax) = ((peMW ax).toNat : ℝ) * 2 ^ (((peEW ax).toNat : ℤ) - 4096) := by
  obtain ⟨hv, hm0, -⟩ := val_pe hx hpos
  rw [toNatBits_ofW64] at hv hm0
  have h52 : (ax >>> 52).toNat = ax.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hE : ax.toNat / 2 ^ 52 < 2048 := by omega
  have hfr : (ax &&& 0xfffffffffffff#64).toNat = ax.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hM : (peMW ax).toNat = peM ax.toNat := by
    unfold peMW peM
    rw [Nat.mod_eq_of_lt hE, BitVec.toNat_or, hfr]
    by_cases h : ax.toNat / 2 ^ 52 = 0
    · rw [ite_eq_left (decide_eq_true (by omega : (ax >>> 52).toNat < 1)), ite_eq_left h,
        show (0#64).toNat = 0 from rfl, Nat.or_zero, Nat.add_zero]
    · rw [ite_eq_right (fun c => by have := of_decide_eq_true c; omega), ite_eq_right h,
        show (0x10000000000000#64).toNat = 2 ^ 52 * 1 from rfl, Nat.or_comm,
        ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 52))]
      omega
  have hEw : (peEW ax).toNat = max (ax.toNat / 2 ^ 52) 1 + 3021 := by
    unfold peEW
    rw [BitVec.toNat_add, show (3021#64).toNat = 3021 from rfl]
    by_cases h : ax.toNat / 2 ^ 52 = 0
    · rw [ite_eq_left (decide_eq_true (by omega : (ax >>> 52).toNat < 1)), h]; rfl
    · rw [ite_eq_right (fun c => by have := of_decide_eq_true c; omega), h52,
        Nat.mod_eq_of_lt (by omega), Nat.max_eq_left (by omega)]
  have hE47 : ax.toNat / 2 ^ 52 ≠ 2047 := by
    intro h
    have h1 := (word_cmp hx (c := 2047 * 2 ^ 52) (by norm_num)).1
    have h2 := sp64_fin_lt hx
    rw [toNatBits_ofW64] at h2
    omega
  have hMlt : peM ax.toNat < 2 ^ 55 := by unfold peM; split_ifs <;> omega
  refine ⟨by rw [hM]; omega, by rw [hM]; exact hMlt, by omega, by omega, ?_⟩
  rw [hv, hM, hEw]
  refine congrArg (fun k : ℤ => (peM ax.toNat : ℝ) * 2 ^ k) ?_
  unfold peE
  rw [Nat.mod_eq_of_lt hE]
  push_cast
  ring

/-- A positive finite word is below `2^63`. -/
private theorem rt_lt63 {c : BitVec 64} (hc : Fin64 (ofW64 c)) (hc0 : 0 < val (ofW64 c)) :
    c.toNat < 2 ^ 63 := by
  by_contra hge
  have := (val_word_sign (ofW64 c) hc).2.1 (by rw [toNatBits_ofW64]; omega)
  linarith only [this, hc0]

section
variable (pool : ℕ → Binary32)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The interval accurate word program computes `rtAccIn4W`. -/
private theorem rtiAccF_eq {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (hn : n ≠ 0) :
    rtiAccF pool (rtAccIn4IR D side4IR) (pcWW ax) n =
      rtAccIn4W pool side4IR D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n))
        (word64 (rtQ0 n)) := by
  obtain ⟨hw, hP, hT⟩ := rt_pre hL hDL hD hRn hx hpos hn
  have e : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  unfold rtiAccF
  rw [← e]
  exact rtAccIn4IR_eval pool hLin side4IR hP hw hT

/-! ### The accurate word programs -/

/-- What the core needs of the accurate word program of `rootn_in`: `rtAccIn4_spec`'s two cases,
for its word. -/
def RtAccIN (D : PAccData) (acc : Exp [.u64, .u64, .u64, .u64] .u64) : Prop :=
  ∀ ax n : BitVec 64, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → n ≠ 0 →
    ((rtiAccF pool acc (pcWW ax) n).toNat < 2 ^ 63 →
      InN64 (rtiAccF pool acc (pcWW ax) n).toNat (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt))) ∧
    (2 ^ 63 ≤ (rtiAccF pool acc (pcWW ax) n).toNat →
      (rtiAccF pool acc (pcWW ax) n).toNat = rtAccIn D (l64AccW (ofW64 ax)) n.toNat
          (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat ∧
        (n.toInt = -4 → val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) =
          val (ExecFloat.Binary.ofNatBits ((rtiAccF pool acc (pcWW ax) n).toNat - 2 ^ 63) :
            Binary64)))

/-- The mid path in front of `rtAccIn4IR` (the FMA ladder). -/
theorem rtAccIN_mid {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    RtAccIN pool D (rtAccMIR nm na (rtMidInIR L E Q) (rtAccIn4IR D side4IR)) := by
  intro ax n hx hpos hn
  have e4 := rtiAccF_eq pool hL hDL hD hRn hLin hx hpos hn
  have ew : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  have e : rtiAccF pool (rtAccMIR nm na (rtMidInIR L E Q) (rtAccIn4IR D side4IR)) (pcWW ax) n =
      rtAccInM4W pool L E Q D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n))
        (word64 (rtQ0 n)) := by
    rw [ew] at e4 ⊢
    exact rtAccInM4IR_eval pool nm na L E Q D _ _ _ _ e4
  rw [e]
  exact rtAccInM4_spec pool hL htab hE hQ hDL hD hRn hx hpos (rt_words1 (rt_one_le hn)) rtDN_mid

/-- The FMA-free mid path in front of the accurate program (the FMA-free ladder). -/
theorem rtAccIN_midN {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nm na : String) :
    RtAccIN pool D (rtAccMIR nm na (rtMidInNIR L E Q) (rtAccIn4IR D side4IR)) := by
  intro ax n hx hpos hn
  have e4 := rtiAccF_eq pool hL hDL hD hRn hLin hx hpos hn
  have ew : pcWW ax = ow (l64AccW (ofW64 ax)) := by
    rw [← pcWW_toNat]; exact (rt_ow_toNat _).symm
  have e : rtiAccF pool (rtAccMIR nm na (rtMidInNIR L E Q) (rtAccIn4IR D side4IR)) (pcWW ax) n =
      rtAccInMN4W pool L E Q D (ow (l64AccW (ofW64 ax))) n (word64 (rtDN n))
        (word64 (rtQ0 n)) := by
    rw [ew] at e4 ⊢
    exact rtAccInMN4IR_eval pool nm na L E Q D _ _ _ _ e4
  rw [e]
  exact rtAccInMN4_spec pool hL htab hE hQ hDL hD hRn hx hpos (rt_words1 (rt_one_le hn)) rtDN_mid

/-- **The accurate word program of `rootn_in`**: the mid path (FMA-free without FMA) in
front of `rtAccIn4IR`. -/
def rtAccInP (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  if nf then
    rtAccMIR "rootn_mid_in_nofma" "rootn_accurate_in_int" (rtMidInNIR L E Q) (rtAccIn4IR D side4IR)
  else rtAccMIR "rootn_mid_in" "rootn_accurate_in_int" (rtMidInIR L E Q) (rtAccIn4IR D side4IR)

theorem rtAccInP_ok {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData} (hDL : L64AccOK L DL = true) {D : PAccData}
    (hD : PAccOK D) (hRn : D.Rn = DL.Rn) (hLin : paLinOK D = true) (nf : Bool) :
    RtAccIN pool D (rtAccInP nf D L E Q) := by
  cases nf
  · exact rtAccIN_mid pool hL htab hE hQ hDL hD hRn hLin _ _
  · exact rtAccIN_midN pool hL htab hE hQ hDL hD hRn hLin _ _

/-- **The core's word encloses `|x|^(1/n)`** unless it fails. -/
theorem rtiMagW_in {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {acc : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : RtAccIN pool D acc)
    {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (hn : n ≠ 0)
    (hf : rtiMagFails nf L E (rtiAcFails pool acc
      (powEqIR [.u64, .u64, .u64, .u64]) ax) ax n = false) :
    InN64 (rtiMagW nf L E (fun W n => rtiAccF pool acc W n) ax n).toNat
      (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have ha63 := rt_lt63 hx hpos
  unfold rtiMagW
  unfold rtiMagFails at hf
  by_cases h1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true h1)]
    have e : val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) = val (ofW64 ax) := by
      rw [h1, show (1#64).toInt = 1 from rfl, Int.cast_one, one_div_one, Real.rpow_one]
    have hw : (ax ||| 0x8000000000000000#64).toNat = ax.toNat + 2 ^ 63 := by
      rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2 ^ 63 * 1 from rfl, Nat.or_comm,
        ← Nat.two_pow_add_eq_or_of_lt ha63]
      omega
    have hfin : ax.toNat < 0x7ff0000000000000 := by
      have := sp64_fin_lt hx
      rw [toNatBits_ofW64] at this
      omega
    rw [e, hw]
    exact inN_exact hfin rfl
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))] at hf ⊢
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hN0 : (n.toInt : ℝ) ≠ 0 := by exact_mod_cast hn0
  obtain ⟨fh, fl, hs, -, hrel, hnh⟩ := pn_split n
  have hnh1 := rt_nh_half hs hn0 hrel
  have hN : val (cvt64F n) + val (pnNl n) ≠ 0 := by rw [hs]; exact hN0
  obtain ⟨fth, ftl, htl, het⟩ := rt_t (nf := nf) hL hx hpos fh fl hnh hnh1 hrel (pnNl_cases n) hN
  have hcr := rt_crude (nf := nf) hL hx hpos fh fth hnh1 hrel hN
  rw [hs] at het hcr
  have hr := rt_rpow hpos _ hn0
  rw [hr]
  refine pcBodyIn_inB hE fth hcr (fun _ => ⟨ftl, htl, ?_⟩) (fun _ _ hF => ?_) hf
  · have h0 := abs_nonneg (Real.logb 2 (val (ofW64 ax)) / n.toInt)
    have h2 : (1 : ℝ) / 2 ^ 78 ≤ 1 / 2 ^ 76 := by norm_num
    have h3 : (37 : ℝ) / 2 ^ 69 ≤ 1185 / 2 ^ 74 := by norm_num
    exact het.trans (add_le_add (mul_le_mul_of_nonneg_right h3 h0) h2)
  rw [← hr]
  have hin := rtAccIn_spec hL hDL hD hRn hx hpos (rt_words1 (rt_one_le hn))
  have h4 := hacc ax n hx hpos hn
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = (rtiAccF pool acc (pcWW ax) n).toNat := ⟨_, rfl⟩
  have eF : rtiAccF pool acc (pcWW ax) n = ow W := by rw [hW]; exact (rt_ow_toNat _).symm
  rw [← hW] at h4
  have hhi : 2 ^ 63 ≤ W → W - 2 ^ 63 < 0x7ff0000000000000 ∧
      |val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) -
          val (ExecFloat.Binary.ofNatBits (W - 2 ^ 63) : Binary64)| <
        val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) / 2 ^ 248 := fun h => by
    have e := (h4.2 h).1
    rw [e] at h ⊢
    exact hin.2 h
  have hlo := h4.1
  have hrpos := Real.rpow_pos_of_pos hpos ((1 : ℝ) / n.toInt)
  have hrn : (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) ^ n.toInt = val (ofW64 ax) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hpos.le, one_div_mul_cancel hN0, Real.rpow_one]
  generalize val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) = r at hlo hhi hrpos hrn ⊢
  change InN64 (rtiAccF pool acc (pcWW ax) n).toNat r
  have hWlt : W < 2 ^ 64 := by rw [hW]; exact BitVec.isLt _
  rw [eF, ow_toNat hWlt]
  by_cases h : W < 2 ^ 63
  · exact hlo h
  obtain ⟨hz, hd⟩ := hhi (by omega)
  obtain ⟨z, hzd⟩ : ∃ z, z = W - 2 ^ 63 := ⟨_, rfl⟩
  rw [← hzd] at hz hd
  have hWz : W = z + 2 ^ 63 := by omega
  have hz63 : z < 2 ^ 63 := by omega
  obtain ⟨B, hB⟩ : ∃ B : Binary64, B = ExecFloat.Binary.ofNatBits z := ⟨_, rfl⟩
  rw [← hB] at hd
  have hBf : Fin64 B := by rw [hB]; exact fin_of_word hz
  have hBbits : ExecFloat.Binary.toNatBits B = z := by
    rw [hB]; exact toNatBits_ofNatBits_lt _ (by omega)
  have hBpos : 0 < val B := by
    have h2 := (abs_lt.1 hd).2
    have h3 : r / 2 ^ 248 ≤ r / 2 := div_le_div_of_nonneg_left hrpos.le (by norm_num)
      (le_self_pow₀ (by norm_num) (by norm_num))
    linarith only [h2, h3, hrpos]
  have hz0 : z ≠ 0 := by
    intro h0
    have := word_nonzero hBf hBpos.ne'
    rw [hBbits, h0] at this
    exact absurd this (by norm_num)
  -- the exact check passes
  unfold rtiAcFails at hF
  rw [eF] at hF
  have hmask : (0x7fffffffffffffff#64).toNat < (ow W).toNat := by
    rw [ow_toNat hWlt, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  rw [decide_eq_true hmask, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hF
  have hzw : (ow W &&& 0x7fffffffffffffff#64).toNat = z := by
    rw [and_lo64, ow_toNat hWlt]; omega
  obtain ⟨hg0, hg1, hge1, hge2, hav⟩ := rt_pe hx hpos ha63
  unfold rtiEqF at hF
  rw [powEqIR_eval pool _ (wb := ow W &&& 0x7fffffffffffffff#64) (wn := n) (wm := peMW ax)
    (we := peEW ax) rfl rfl rfl rfl (by omega) (by omega) hg0 hg1 hge1 hge2, hzw] at hF
  have heq : powEqM z n.toInt (peMW ax).toNat (((peEW ax).toNat : ℤ) - 4096) = true := by
    by_contra c
    rw [ite_eq_right c] at hF
    exact absurd hF (by decide)
  rw [← hBbits] at heq
  have hBn := (powEqM_spec hBf hBpos hn0 hg0 hg1 _).1 heq
  rw [← hav] at hBn
  have hBr : val B = r := by
    refine (zpow_left_inj₀ hBpos.le hrpos.le hn0).1 ?_
    rw [hBn, hrn]
  rw [hWz]
  exact inN_exact hz (by rw [← hB]; exact hBr)

/-- **The core never fails for `-4 ≤ n ≤ 4`.** -/
theorem rtiMag_nf {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {acc : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : RtAccIN pool D acc)
    {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (hn0 : n ≠ 0) (hn1 : -4 ≤ n.toInt) (hn2 : n.toInt ≤ 4) :
    rtiMagFails nf L E (rtiAcFails pool acc
      (powEqIR [.u64, .u64, .u64, .u64]) ax) ax n = false := by
  have ha63 := rt_lt63 hx hpos
  unfold rtiMagFails
  by_cases h1 : n = 1#64
  · rw [ite_eq_left (decide_eq_true h1)]
  rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
  have hF : rtiAcFails pool acc
      (powEqIR [.u64, .u64, .u64, .u64]) ax (pcWW ax) n = false := by
    have hni0 : n.toInt ≠ 0 := fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have hN0 : (n.toInt : ℝ) ≠ 0 := by exact_mod_cast hni0
    have hfar : n.toInt ≠ 1 → n.toInt ≠ -4 → RtFarN n.toInt := fun a b => by
      unfold RtFarN; omega
    have hni1 : n.toInt ≠ 1 := fun h => h1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have hin := rtAccIn_spec hL hDL hD hRn hx hpos (rt_words1 (rt_one_le hn0))
    have h4 := hacc ax n hx hpos hn0
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = (rtiAccF pool acc (pcWW ax) n).toNat := ⟨_, rfl⟩
    have eF : rtiAccF pool acc (pcWW ax) n = ow W := by rw [hW]; exact (rt_ow_toNat _).symm
    rw [← hW] at h4
    have hhi : 2 ^ 63 ≤ W → W - 2 ^ 63 < 0x7ff0000000000000 ∧
        |val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) -
            val (ExecFloat.Binary.ofNatBits (W - 2 ^ 63) : Binary64)| <
          val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) / 2 ^ 248 := fun h => by
      have e := (h4.2 h).1
      rw [e] at h ⊢
      exact hin.2 h
    have hm4 := fun h => (h4.2 h).2
    have hrpos := Real.rpow_pos_of_pos hpos ((1 : ℝ) / n.toInt)
    have hrn : (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) ^ n.toInt = val (ofW64 ax) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hpos.le, one_div_mul_cancel hN0, Real.rpow_one]
    have hfar54 : n.toInt ≠ -4 → ∀ q f : ℤ, |q| < 2 ^ 54 →
        |val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) - q * 2 ^ f| <
          val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) / 2 ^ 248 →
        val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) = q * 2 ^ f := fun h4n q f hq h =>
      rt_far54 (onGrid_val hx) hpos (hfar hni1 h4n) hq h
    generalize val (ofW64 ax) ^ ((1 : ℝ) / n.toInt) = r at hhi hrpos hrn hfar54 hm4
    unfold rtiAcFails
    rw [eF]
    by_cases hm : (0x7fffffffffffffff#64).toNat < (ow W).toNat
    swap
    · rw [decide_eq_false hm, Bool.false_and]
    have hW63 : 2 ^ 63 ≤ W := by
      have h2 : (ow W).toNat ≤ W := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
      rw [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl] at hm
      omega
    obtain ⟨hz, hd⟩ := hhi hW63
    obtain ⟨z, hzd⟩ : ∃ z, z = W - 2 ^ 63 := ⟨_, rfl⟩
    rw [← hzd] at hz hd
    have hWlt : W < 2 ^ 64 := by omega
    have hz63 : z < 2 ^ 63 := by omega
    obtain ⟨B, hB⟩ : ∃ B : Binary64, B = ExecFloat.Binary.ofNatBits z := ⟨_, rfl⟩
    rw [← hB] at hd
    have hBf : Fin64 B := by rw [hB]; exact fin_of_word hz
    have hBbits : ExecFloat.Binary.toNatBits B = z := by
      rw [hB]; exact toNatBits_ofNatBits_lt _ (by omega)
    have hBpos : 0 < val B := by
      have h2 := (abs_lt.1 hd).2
      have h3 : r / 2 ^ 248 ≤ r / 2 := div_le_div_of_nonneg_left hrpos.le (by norm_num)
        (le_self_pow₀ (by norm_num) (by norm_num))
      linarith only [h2, h3, hrpos]
    have hz0 : z ≠ 0 := by
      intro h0
      have := word_nonzero hBf hBpos.ne'
      rw [hBbits, h0] at this
      exact absurd this (by norm_num)
    -- the named binary64 is the root
    have hBr : r = val B := by
      by_cases h4n : n.toInt = -4
      · rw [hB, hzd]; exact hm4 hW63 h4n
      obtain ⟨q, f, hq, hqv⟩ : ∃ q f : ℤ, |q| < 2 ^ 54 ∧ val B = q * 2 ^ f := by
        obtain ⟨m, e, he, hm, -⟩ := onGrid_val hBf
        exact ⟨m, e, lt_trans hm (by norm_num), he⟩
      rw [hqv] at hd ⊢
      exact hfar54 h4n q f hq hd
    have hzw : (ow W &&& 0x7fffffffffffffff#64).toNat = z := by
      rw [and_lo64, ow_toNat hWlt]; omega
    obtain ⟨hg0, hg1, hge1, hge2, hav⟩ := rt_pe hx hpos ha63
    have heq : powEqM z n.toInt (peMW ax).toNat (((peEW ax).toNat : ℤ) - 4096) = true := by
      rw [← hBbits]
      refine (powEqM_spec hBf hBpos hni0 hg0 hg1 _).2 ?_
      rw [← hBr, hrn, hav]
    unfold rtiEqF
    rw [powEqIR_eval pool _ (wb := ow W &&& 0x7fffffffffffffff#64) (wn := n) (wm := peMW ax)
      (we := peEW ax) rfl rfl rfl rfl (by omega) (by omega) hg0 hg1 hge1 hge2, hzw,
      ite_eq_left heq, decide_eq_true hm]
    rfl
  rw [hF]
  unfold pcBodyInFails
  split_ifs <;> simp

end

/-! ## The program -/

/-- The interval accurate word program never fails. -/
theorem rtAccInP_nf (nf : Bool) (D : PAccData) (L : L64Words) (E : E64Words) (Q : DdWords)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccInP nf D L E Q).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false := by
  cases nf
  · exact rtAccInM4_nf _ _ _ L E Q D ρ
  · exact rtAccInMN4_nf _ _ _ L E Q D ρ

/-- The exact check never fails. -/
private theorem powEqIR_nf (ρ : Env [.u64, .u64, .u64, .u64]) :
    (powEqIR [.u64, .u64, .u64, .u64]).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- The call of the core computes a word function, `rtiMagW` around `rtiAcW0`. -/
private theorem rtiCallIR_ok (name : String) (acc eq : Exp [.u64, .u64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) :
    ∃ M : BitVec 64 → BitVec 64 → BitVec 64,
      PnMagOK (fun ax n => rtiCallIR nf name acc eq L E ax n) M ∧
      ∀ ax n, M ax n = rtiMagW nf L E (fun W n =>
        rtiAcW0 (fun w => ExecFloat.Binary.ofNatBits w) acc eq ax W n) ax n := by
  refine ⟨fun ax n => (rtiMagWIR nf acc eq L E).evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons n (.cons ax .nil)), ?_, fun ax n => rtiMagWIR_eval_zero _ _ _ L E ax n⟩
  intro Γ' ax n ρ
  rfl

/-- Both ends satisfy the special values when each is one of two functions that do. -/
private theorem rootnEnds_sel {f g h : Binary64 → BitVec 64 → Binary64} (hf : RootnEnds64 f)
    (hg : RootnEnds64 g) (hh : ∀ x n, h x n = f x n ∨ h x n = g x n) : RootnEnds64 h := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  refine ⟨fun x => ?_, fun x n a => ?_, fun x n a b => ?_, fun x n a b c d => ?_,
    fun x n a b c => ?_, fun x n a b c d => ?_⟩
  · rcases hh x 0 with e | e <;> rw [e]
    exacts [f1 x, g1 x]
  · rcases hh x n with e | e <;> rw [e]
    exacts [f2 x n a, g2 x n a]
  · rcases hh x n with e | e <;> rw [e]
    exacts [f3 x n a b, g3 x n a b]
  · rcases hh x n with e | e <;> rw [e]
    exacts [f4 x n a b c d, g4 x n a b c d]
  · rcases hh x n with e | e <;> rw [e]
    exacts [f5 x n a b c, g5 x n a b c]
  · rcases hh x n with e | e <;> rw [e]
    exacts [f6 x n a b c d, g6 x n a b c d]

/-- The sign word of `x`. -/
private theorem rt_sx (x : Binary64) :
    (word64 x &&& 0x8000000000000000#64) = 0#64 ∨
      (word64 x &&& 0x8000000000000000#64) = 0x8000000000000000#64 := by
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · left; apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_left hs]; rfl
  · right; apply BitVec.eq_of_toNat_eq; rw [sx_toNatD, ite_eq_right hs]; rfl

/-- Each end of `rootn_in`'s shell is that of `rootn`'s around the core's lower or upper end. -/
private theorem rootnGIW_sel (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64)
    (n : BitVec 64) :
    ((rootnGIW mag x n).1 = rootnG (magLo64 mag) x n ∨
        (rootnGIW mag x n).1 = rootnG (magHi64 mag) x n) ∧
      ((rootnGIW mag x n).2.1 = rootnG (magLo64 mag) x n ∨
        (rootnGIW mag x n).2.1 = rootnG (magHi64 mag) x n) := by
  simp only [rootnGIW, rootnG, magLo64, magHi64]
  rcases rt_sx x with hs | hs <;> rw [hs] <;>
    simp only [decide_eq_true_eq, show ¬ (0#64 = 0x8000000000000000#64) by decide, ↓reduceIte,
      BitVec.or_zero] <;>
    split_ifs <;> simp [dupE64, magE64]

/-- The ends on `rootn`'s domain. -/
private theorem rootnGIW_dom {mag : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64}
    {n : BitVec 64} (hd : RootnDom64 x n)
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      InN64 (mag (word64 x &&& 0x7fffffffffffffff#64) n).toNat
        (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ ((1 : ℝ) / n.toInt))) :
    EnclX (rootnGIW mag x n).1 (rootnGIW mag x n).2.1 (rootR (val x) n.toInt) := by
  obtain ⟨hxf, hx0, hn, hpo⟩ := hd
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0
  have hax : (word64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_toNatD x
  have haf : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) := by
    rw [ofW64_ax]; exact abs_fin hxf
  have hav : val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) = |val x| := by
    rw [ofW64_ax]; exact val_abs hxf
  have hin := hmag haf (by rw [hav]; exact abs_pos.2 hx0)
  rw [hav] at hin
  have c1 : ¬ (0x7ff0000000000000#64).toNat < (word64 x &&& 0x7fffffffffffffff#64).toNat := by
    rw [hax, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  have c2 : ¬ (word64 x &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat := by
    rw [hax, show (1#64).toNat = 1 from rfl]; omega
  have c3 : ¬ word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [hax, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
    omega
  have hneg : val x < 0 → n &&& 1#64 = 1#64 := fun hx => by
    rcases hpo with h | h
    · exact absurd h (not_lt.2 hx.le)
    · apply BitVec.eq_of_toNat_eq
      have h2 : n.toNat % 2 = 1 := by
        unfold OddN at h
        rw [BitVec.toInt_eq_toNat_cond] at h
        split_ifs at h <;> omega
      rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, pow_one, h2]
  have hsign : (word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64) ↔ val x < 0 := by
    constructor
    · intro hs
      refine lt_of_le_of_ne ((val_word_sign x hxf).2.1 ?_) hx0
      by_contra hlt
      have h2 := congrArg BitVec.toNat hs
      rw [sx_toNatD, ite_eq_left (by omega),
        show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl] at h2
      exact absurd h2 (by norm_num)
    · intro hx
      have hge : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun h =>
        absurd ((val_word_sign x hxf).1 h) (not_le.2 hx)
      apply BitVec.eq_of_toNat_eq
      rw [sx_toNatD, ite_eq_right hge]; rfl
  have e : rootnGIW mag x n = magE64 (mag (word64 x &&& 0x7fffffffffffffff#64) n)
      (decide (word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64)) := by
    unfold rootnGIW
    simp only [decide_eq_true_eq]
    rw [ite_eq_right (show ¬ n = 0#64 from hn), ite_eq_right c1, ite_eq_right c2,
      ite_eq_right c3]
    by_cases ho : n &&& 1#64 = 1#64
    · rw [ite_eq_left ho]
    rw [ite_eq_right ho, ite_eq_right]
    exact fun hs => ho (hneg (hsign.1 hs))
  rw [e]
  have hr := Real.rpow_pos_of_pos (abs_pos.2 hx0) ((1 : ℝ) / n.toInt)
  have hpair := dec_enclX64 hin
  unfold rootR magE64
  by_cases hx : val x < 0
  · rw [decide_eq_true (hsign.2 hx), ite_eq_left rfl, ite_eq_left hx, ← abs_of_neg hx]
    generalize mag (word64 x &&& 0x7fffffffffffffff#64) n = m at hpair ⊢
    have h := Mathri.Atan2.enclX_neg64 (decLo64_lt m) (decHi64_lt m) 
      (v := |val x| ^ ((1 : ℝ) / n.toInt)) hpair hr
    have key : ∀ w : BitVec 64, w.toNat < 2 ^ 63 →
        ofW64 (w ||| 0x8000000000000000#64) = ExecFloat.Binary.ofNatBits (w.toNat + 2 ^ 63) := by
      intro w hw
      show ExecFloat.Binary.ofNatBits (w ||| 0x8000000000000000#64).toNat = _
      rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2 ^ 63 * 1 from rfl, Nat.or_comm,
        ← Nat.two_pow_add_eq_or_of_lt hw, Nat.mul_one]
      exact congrArg (fun k => (ExecFloat.Binary.ofNatBits k : Binary64)) (Nat.add_comm _ _)
    simp only [key _ (decHi64_lt m), key _ (decLo64_lt m)]
    exact h
  · have hs : ¬ (word64 x &&& 0x8000000000000000#64 = 0x8000000000000000#64) :=
      fun h => hx (hsign.1 h)
    rw [decide_eq_false hs, ite_eq_right (by decide : ¬ false = true), ite_eq_right hx,
      ← abs_of_nonneg (not_lt.1 hx)]
    exact hpair

/-- The program of `rootn_in`: the interval shell around the core's call `name`. -/
def rootnINIR (nf : Bool) (name : String) (D : PAccData) (L : L64Words) (E : E64Words)
    (Q : DdWords) : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  rootnIRI fun ax n => rtiCallIR nf name (rtAccInP nf D L E Q)
    (powEqIR [.u64, .u64, .u64, .u64]) L E ax n

/-- **`rootn_in` keeps its promise**, with no axiom. -/
theorem rootnIN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) :
    RootnSpec64In (Fn2NDI.run ⟨"mathri_rootn_in", rootnINIR nf name D L E Q⟩)
      (Fn2NDI.fails ⟨"mathri_rootn_in", rootnINIR nf name D L E Q⟩) := by
  have hacc := rtAccInP_ok (fun w => ExecFloat.Binary.ofNatBits w) hI htab hE hQ hDL hD hRn hLin nf
  have hfok : PnMagFOK (fun ax n => rtiCallIR nf name (rtAccInP nf D L E Q)
      (powEqIR [.u64, .u64, .u64, .u64]) L E ax n)
      (fun ax n => rtiMagFails nf L E (rtiAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (rtAccInP nf D L E Q) (powEqIR [.u64, .u64, .u64, .u64]) ax) ax n) := by
    intro Γ' ax n ρ
    unfold rtiCallIR
    rw [pnCall_fails, rtiMagWIR_fails _ (rtAccInP_nf nf D L E Q) powEqIR_nf]
  obtain ⟨M, hok, hM⟩ := rtiCallIR_ok (nf := nf) name (rtAccInP nf D L E Q)
    (powEqIR [.u64, .u64, .u64, .u64]) L E
  have hrun : ∀ x n, Fn2NDI.run ⟨"mathri_rootn_in", rootnINIR nf name D L E Q⟩ x n =
      ((rootnGIW M x n).1, (rootnGIW M x n).2.1) := fun x n =>
    congrArg (fun p : Ends64 => (p.1, p.2.1)) (rootnIRI_eval hok x n)
  have hfail : ∀ x n, Fn2NDI.fails ⟨"mathri_rootn_in", rootnINIR nf name D L E Q⟩ x n =
      rootnGF (fun ax n => rtiMagFails nf L E (rtiAcFails (fun w => ExecFloat.Binary.ofNatBits w)
        (rtAccInP nf D L E Q) (powEqIR [.u64, .u64, .u64, .u64]) ax) ax n) x n :=
    fun x n => rootnIRI_fails hfok x n
  refine ⟨fun x n hd hf => ?_, ?_, ?_, fun x n h1 h2 => ?_⟩
  · rw [hfail] at hf
    rw [hrun]
    refine rootnGIW_dom hd (fun hx hpos => ?_)
    have hc := rootnGF_mag hf hd
    obtain ⟨-, -, hn, -⟩ := hd
    have h := rtiMagW_in (nf := nf) (fun w => ExecFloat.Binary.ofNatBits w) hI hE hDL hD hRn hacc
      hx hpos hn hc
    have e : ∀ ax : BitVec 64,
        rtiMagFails nf L E (rtiAcFails (fun w => ExecFloat.Binary.ofNatBits w)
          (rtAccInP nf D L E Q) (powEqIR [.u64, .u64, .u64, .u64]) ax) ax n =
          false →
        rtiMagW nf L E (fun W n => rtiAcW0 (fun w => ExecFloat.Binary.ofNatBits w)
          (rtAccInP nf D L E Q) (powEqIR [.u64, .u64, .u64, .u64]) ax W n) ax n =
        rtiMagW nf L E (fun W n => rtiAccF (fun w => ExecFloat.Binary.ofNatBits w)
          (rtAccInP nf D L E Q) W n) ax n := fun ax hf => by
      rw [← rtiMagWIR_eval_zero, rtiMagWIR_eval_of _ _ _ _ _ _ _ hf]
    rw [hM, e _ hc]
    exact h
  · refine rootnEnds_sel (rootnG_ends (mag := magLo64 M)) (rootnG_ends (mag := magHi64 M))
      (fun x n => ?_)
    rw [hrun]
    exact (rootnGIW_sel M x n).1
  · refine rootnEnds_sel (rootnG_ends (mag := magLo64 M)) (rootnG_ends (mag := magHi64 M))
      (fun x n => ?_)
    rw [hrun]
    exact (rootnGIW_sel M x n).2
  · rw [hfail]
    exact rootnGF_nf (fun hn ax hx hpos => rtiMag_nf _ hI E hDL hD hRn
      hacc hx hpos hn h1 h2) x

end Mathri.Rootn
