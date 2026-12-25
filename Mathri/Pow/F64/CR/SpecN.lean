/-
The correctly rounded binary64 `pown` (`pownIR` around the core `pncCallIR`):

* `pownCR_exact`: a run that does not fail rounds `x^n` to nearest, with no axiom: for `|n| ≤ 2^53`
  it is `pow`'s core on the exact `RN(n)` (`pcMagW_cr`); otherwise `p0`'s `th`, `tl` from the split
  `n = nh + nl` (`pn_crude`, `pn_t`) meet the bounds of `pow`'s steps from `th`, `tl` on
  (`pcBody_cr`), and the accurate path on `Y = |n|`, `E = 1075 (+ 2048)` rounds where it decides
  (`paAccYE_spec`);
* `pownCR_noFail`: no run with `-180 ≤ n ≤ 13113` fails, by `pow`'s `Mathri.TMD.pow_tmd`
  (`pcMag_nf`). For any other `n` no search backs an axiom: a run fails where the accurate path
  cannot decide.
-/
module

public import Mathri.Pow.F64.CR.FnN
public import Mathri.Pow.F64.CR.ShellN
public import Mathri.Pow.F64.CR.NoFail
public import Mathri.Pow.F64.Split
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.ShellN

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW l64AccLin_pre)

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## `n` -/

/-- The test `pncSmall`: `|n| ≤ 2^53`. -/
theorem pncSmall_iff (n : BitVec 64) : pncSmall n = true ↔ |n.toInt| ≤ 2 ^ 53 := by
  unfold pncSmall
  rw [decide_eq_true_iff, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond, abs_le,
    show (0x20000000000000#64).toNat = 2 ^ 53 from rfl, show (0x40000000000001#64).toNat = 2 ^ 54 + 1 from rfl]
  have h1 := n.isLt
  split_ifs <;> constructor <;> intro h <;> omega

/-- `RN(n) = n` for `|n| ≤ 2^53`. -/
theorem cvt64_small {n : BitVec 64} (h : |n.toInt| ≤ 2 ^ 53) :
    Fin64 (cvt64F n) ∧ val (cvt64F n) = n.toInt := by
  obtain ⟨f, v⟩ := cvt64_spec n
  refine ⟨f, v.trans (roundAt_of_onGrid ?_)⟩
  rcases lt_or_eq_of_le h with h' | h'
  · exact ⟨n.toInt, 0, by simp, by exact_mod_cast h', by norm_num⟩
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 53) |>.1 h' with e | e
    · exact ⟨2 ^ 52, 1, by rw [e]; push_cast; norm_num, by norm_num, by norm_num⟩
    · exact ⟨-2 ^ 52, 1, by rw [e]; push_cast; norm_num, by norm_num, by norm_num⟩

/-- `RN(n)` for any `n ≠ 0`. -/
theorem cvt64_near {n : BitVec 64} (h0 : n ≠ 0#64) :
    Fin64 (cvt64F n) ∧ |(n.toInt : ℝ) - val (cvt64F n)| ≤ 102 / 100 / 2 ^ 53 * |val (cvt64F n)| ∧
      1 ≤ |val (cvt64F n)| ∧ |val (cvt64F n)| ≤ 2 ^ (64 : ℤ) := by
  obtain ⟨fy, vy⟩ := cvt64_spec n
  have e := weaken_η (roundAt_err (n.toInt : ℝ))
  rw [← vy] at e
  have n0 : n.toInt ≠ 0 := fun g => h0 (BitVec.eq_of_toInt_eq (by rw [g]; rfl))
  have n1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs n0
  have n2 : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have a := BitVec.toInt_lt (x := n)
    have b := BitVec.le_toInt (x := n)
    rw [← Int.cast_abs]
    exact_mod_cast abs_le.2 ⟨by simpa using b, by simpa using a.le⟩
  have v1 : 1 ≤ |val (cvt64F n)| := by
    rw [vy]
    rcases lt_or_gt_of_ne n0 with g | g
    · have := Model.roundAt_mono fmt (show (n.toInt : ℝ) ≤ ((-1 : ℤ) : ℝ) by exact_mod_cast (by omega : n.toInt ≤ -1))
      rw [roundAt_of_onGrid (onGrid_int (-1) (by norm_num)), Int.cast_neg, Int.cast_one] at this
      exact le_trans (by linarith only [this]) (neg_le_abs _)
    · have := Model.roundAt_mono fmt (show ((1 : ℤ) : ℝ) ≤ (n.toInt : ℝ) by exact_mod_cast (by omega : 1 ≤ n.toInt))
      rw [roundAt_of_onGrid (onGrid_int 1 (by norm_num)), Int.cast_one] at this
      exact this.trans (le_abs_self _)
  have a := abs_le_of_sub e
  have b := abs_sub_abs_le_abs_sub (n.toInt : ℝ) (val (cvt64F n))
  rw [abs_sub_comm] at e
  rw [show (2 : ℝ) ^ (64 : ℤ) = 2 * 2 ^ 63 by norm_num]
  exact ⟨fy, by linarith only [e, b, n1, v1], v1, by linarith only [a, n2]⟩

/-- `n·L` for a rounded `n`. -/
theorem cvt_mul {n v : ℝ} (h : |n - v| ≤ 102 / 100 / 2 ^ 53 * |v|) (L : ℝ) :
    |n * L - v * L| ≤ 102 / 100 / 2 ^ 53 * |v * L| := by
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg L)

/-- `Y` and `E` of `n`: `n = ±Y·2^(E mod 2048 - 1075)` with the exponent `1075`. -/
theorem pncYE (n : BitVec 64) :
    (pncE n).toNat % 2048 ≤ 1086 ∧ 953 ≤ (pncE n).toNat % 2048 ∧ (pncE n).toNat < 2 ^ 12 ∧
      (n.toInt : ℝ) = (if (pncE n).toNat / 2048 % 2 = 1 then -1 else 1) * ((pncY n).toNat : ℝ) *
        (2 : ℝ) ^ ((((pncE n).toNat % 2048 : ℕ) : ℤ) - 1075) := by
  have h1 := n.isLt
  unfold pncE pncY
  by_cases h : (0x7fffffffffffffff#64).toNat < n.toNat
  · simp only [h, decide_true, ite_true]
    have ht : n.toInt = -((2 ^ 64 - n.toNat : ℕ) : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond]
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      split_ifs <;> omega
    have hy : (0#64 - n).toNat = 2 ^ 64 - n.toNat := by
      rw [BitVec.toNat_sub]
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      rw [show (0#64).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [hy, ht, show (3123#64).toNat % 2048 = 1075 from rfl, show (3123#64).toNat / 2048 % 2 = 1 from rfl]
    push_cast; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have ht : n.toInt = (n.toNat : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond]
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      split_ifs <;> omega
    refine ⟨by decide, by decide, by decide, ?_⟩
    rw [ht, show (1075#64).toNat % 2048 = 1075 from rfl, show (1075#64).toNat / 2048 % 2 = 0 from rfl]
    push_cast; ring

/-! ## The accurate path for `|n| > 2^53` -/

set_option maxRecDepth 100000 in
/-- **`pown`'s accurate path's word program** computes `paAccYE` on `|n|` and `E`. -/
private theorem pncAccF_eq (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} (n : BitVec 64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (hyL : |(n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pncAccF pool (paAccIR D [.u64, .u64, .u64]) (pcWW ax) n =
      ow (paAccYE D (l64AccW (ofW64 ax)) (pncY n).toNat (pncE n).toNat) := by
  have hW : (pcWW ax).toNat = l64AccW (ofW64 ax) := pcWW_toNat ax
  obtain ⟨e1, e2, e3, e4⟩ := pncYE n
  have hy64 : |(n.toInt : ℝ)| < 2 ^ 64 := by
    have h1 := BitVec.toInt_lt (x := n)
    have h2 := BitVec.le_toInt (x := n)
    have : |n.toInt| < 2 ^ 64 := by rw [abs_lt]; constructor <;> push_cast at h1 h2 <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have hP : PPre D (pcWW ax).toNat (pncY n).toNat (pncE n).toNat := by
    rw [hW]
    exact ⟨by rw [hRn]; exact (l64AccLin_pre hI hDL hx hpos).1, e3, e2, e1,
      (paToff_err e1 e4 hy64 hyL (paLog_err hI hDL hD hRn hx hpos)).2⟩
  have h := paAccIR_eval pool hLin (Γ := [.u64, .u64, .u64])
    (.cons (pcWW ax) (.cons (pncY n) (.cons (pncE n) .nil)))
    (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [Lin.word_cons_succ, Lin.word_cons_succ, Lin.word_cons_zero]) hP
  unfold pncAccF
  rw [h, hW]

set_option maxRecDepth 100000 in
/-- **`pown`'s accurate path rounds `x^n`** where it does not fail. -/
private theorem pncAc_ok (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} (n : BitVec 64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (hyL : |(n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax))| ≤ 1100)
    (hf : pncAcFails pool (paAccIR D [.u64, .u64, .u64]) (pcWW ax) n = false) :
    RN64 (ofW64 (pncAcW pool (paAccIR D [.u64, .u64, .u64]) (pcWW ax) n))
      ((2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (val (ofW64 ax)))) := by
  have hA := pncAccF_eq pool hI hDL hD hRn hLin n hx hpos hyL
  unfold pncAcFails at hf
  unfold pncAcW
  rw [hf]
  simp only [Bool.false_eq_true, ite_false]
  rw [hA] at hf ⊢
  have hu : paAccYE D (l64AccW (ofW64 ax)) (pncY n).toNat (pncE n).toNat ≠ paUnd := by
    intro e; rw [e] at hf; exact absurd rfl (of_decide_eq_false hf)
  obtain ⟨e1, -, -, e4⟩ := pncYE n
  have hy64 : |(n.toInt : ℝ)| < 2 ^ 64 := by
    have h1 := BitVec.toInt_lt (x := n)
    have h2 := BitVec.le_toInt (x := n)
    have : |n.toInt| < 2 ^ 64 := by rw [abs_lt]; constructor <;> push_cast at h1 h2 <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  obtain ⟨hlt, hrn⟩ := paAccYE_spec hI hDL hD hRn hx hpos e1 e4 hy64 hyL hu
  rw [← pd_rpow hpos]
  show RN64 (ExecFloat.Binary.ofNatBits (ow _).toNat) _
  rwa [ow_toNat hlt]

/-! ## The core -/

set_option maxRecDepth 100000 in
/-- **The core's word rounds `|x|^n` to nearest** unless it fails, below `2^63`: `pow`'s core for
`|n| ≤ 2^53`, else `pow`'s steps from the split exponent's `th`, `tl` on. -/
private theorem pncMagW_cr (pool : ℕ → Binary32) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ex : Exp [.f64, .u64] .u64}
    (hEx : ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      pcExFails pool ex ax y = false → RN64 (ofW64 (pcExF pool ex ax y)) (val (ofW64 ax) ^ val y))
    {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaRef pool D acc) {ax n : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (hf : pncMagFails nf L E (pcMagFails nf L E (pcAcFails pool acc ex))
      (pncAcFails pool (paAccIR D [.u64, .u64, .u64])) ax n = false) :
    (pncMagW nf L E (pcMagW nf L E (pcAcW pool acc ex))
        (pncAcW pool (paAccIR D [.u64, .u64, .u64])) ax n).toNat < 2 ^ 63 ∧
      RN64 (ofW64 (pncMagW nf L E (pcMagW nf L E (pcAcW pool acc ex))
        (pncAcW pool (paAccIR D [.u64, .u64, .u64])) ax n)) (val (ofW64 ax) ^ n.toInt) := by
  unfold pncMagW
  unfold pncMagFails at hf
  by_cases hs : pncSmall n = true
  · rw [ite_eq_left hs] at hf ⊢
    obtain ⟨fy, vy⟩ := cvt64_small ((pncSmall_iff n).1 hs)
    obtain ⟨h1, h2⟩ := pcMagW_cr hL hE (pcAc_ok_ref pool hL hDL hD hRn hLin hEx href) hx hpos fy hf
    rw [vy, Real.rpow_intCast] at h2
    exact ⟨h1, h2⟩
  rw [ite_eq_right hs] at hf ⊢
  obtain ⟨fh, fl, hsum, hnl, hrel, hnh⟩ := pn_split n
  have hX : val (ofW64 ax) ^ n.toInt =
      (2 : ℝ) ^ ((val (cvt64F n) + val (pnNl n)) * Real.logb 2 (val (ofW64 ax))) := by
    rw [hsum, ← Real.rpow_intCast, pd_rpow hpos]
  have hr0 : 0 < (2 : ℝ) ^ ((val (cvt64F n) + val (pnNl n)) * Real.logb 2 (val (ofW64 ax))) :=
    Mathri.Real.two_rpow_pos _
  refine ⟨by rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide), ?_⟩
  rw [hX]
  apply rn64_mask hr0
  obtain ⟨fth, hcr⟩ := pn_crude hL hx hpos fh fl hnh hnl hrel
  unfold pncBigW
  unfold pncBigFails at hf
  refine pcBody_cr hE fth hcr (fun hth => ?_) (fun h1 h2 hF => ?_) hf
  · obtain ⟨-, ftl, htl, het⟩ := pn_t hL hx hpos fh fl hnh hnl hrel (hth.trans (by norm_num))
    exact ⟨ftl, htl, het⟩
  · rw [hsum] at hcr ⊢
    refine pncAc_ok pool hL hDL hD hRn hLin n hx hpos ?_ hF
    set th := val (pnTh nf L ax (cvt64F n) (pnNl n))
    have h3 : |th| ≤ 1076 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    have h4 : 1 / 2 ^ 40 * |th| ≤ 1 / 2 ^ 40 * 1076 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    obtain ⟨h5, h6⟩ := abs_le.1 hcr
    rw [abs_le]; constructor <;> linarith only [h1, h2, h4, h5, h6]

/-! ## The program -/

section
variable (pool : ℕ → Binary32)

set_option maxRecDepth 100000 in
private theorem pncMagWIR_eval (powName : String) (accP : Exp [.u64, .u64, .u64] .u64)
    (ex : Exp [.f64, .u64] .u64) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words)
    (ax n : BitVec 64) :
    (pncMagWIR nf powName accP ex acc L E).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons ax .nil)) =
      pncMagW nf L E (pcMagW nf L E (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) accP ex))
        (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) acc) ax n := by
  simp only [pncMagWIR, Exp.evalP, Env.get, pcCallIR_ok powName accP ex L E, pncBigIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pncMagWIR_fails (powName : String) {accP : Exp [.u64, .u64, .u64] .u64}
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) (ax n : BitVec 64) :
    (pncMagWIR nf powName accP ex acc L E).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons ax .nil)) =
      pncMagFails nf L E (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) accP ex))
        (pncAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc) ax n := by
  simp only [pncMagWIR, Exp.failsP, Exp.evalP, Env.get, pcCallIR_fok powName haccP ex L E,
    pncBigIR_fails _ hacc, Bool.false_or, Bool.or_false]
  rfl

end

theorem pncCallIR_ok (name powName : String) (accP : Exp [.u64, .u64, .u64] .u64)
    (ex : Exp [.f64, .u64] .u64) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) :
    PnMagOK (fun ax n => pncCallIR nf name powName accP ex acc L E ax n)
      (pncMagW nf L E (pcMagW nf L E (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) accP ex))
        (pncAcW (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax n ρ
  unfold pncCallIR
  exact pncMagWIR_eval powName accP ex acc L E _ _

private theorem pncCallIR_fok (name powName : String) {accP : Exp [.u64, .u64, .u64] .u64}
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) {acc : Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false) (L : L64Words)
    (E : E64Words) :
    PnMagFOK (fun ax n => pncCallIR nf name powName accP ex acc L E ax n)
      (pncMagFails nf L E (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) accP ex))
        (pncAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := by
  intro Γ' ax n ρ
  unfold pncCallIR
  rw [pnCall_fails, pncMagWIR_fails powName haccP ex hacc]

/-- **A run of the program that does not fail rounds `x^n` correctly**, with no axiom: `pown`'s
shell around the core's call, with `pow`'s core `powName` for `|n| ≤ 2^53`, the accurate path
an accurate path of `PaRef` and the exact path `pxIR`. -/
theorem pownCR_exact {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) (name powName : String)
    {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    {x : Binary64} {n : BitVec 64}
    (hf : (pownIR (fun ax n => pncCallIR nf name powName acc pxIR
      (paAccIR D [.u64, .u64, .u64]) L E ax n)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = false)
    (hxf : Fin64 x) (hx0 : val x ≠ 0) :
    RN64 ((pownIR (fun ax n => pncCallIR nf name powName acc pxIR
      (paAccIR D [.u64, .u64, .u64]) L E ax n)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))) (val x ^ n.toInt) := by
  rw [pownIR_fails (pncCallIR_fok name powName hacc _ (paAccIR_nf D) L E)] at hf
  rw [pownIR_eval (pncCallIR_ok name powName _ _ _ L E)]
  refine (pownG_dom_at _ (fun z r => r ≠ 0 ∧ RN64 z r) ⟨one_ne_zero, rn64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn64_neg hm h.1 h.2⟩) (fun hn h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pncMagW_cr _ hI hE hDL hD hRn hLin (fun ax y => px_ex _ ax y) href h1 h2
    (pownGF_mag hf hxf hx0 hn)
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

/-- **No run with `-180 ≤ n ≤ 13113` fails**, by the axiom `Mathri.TMD.pow_tmd`. -/
theorem pownCR_noFail {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (E : E64Words) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) (name powName : String)
    {acc : Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (x : Binary64) {n : BitVec 64}
    (hn1 : -180 ≤ n.toInt) (hn2 : n.toInt ≤ 13113) :
    (pownIR (fun ax n => pncCallIR nf name powName acc pxIR
      (paAccIR D [.u64, .u64, .u64]) L E ax n)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = false := by
  rw [pownIR_fails (pncCallIR_fok name powName hacc _ (paAccIR_nf D) L E)]
  refine pownGF_nf (fun ax hx hpos => ?_) x
  unfold pncMagFails
  have hn : |n.toInt| ≤ 2 ^ 53 := abs_le.2 ⟨by omega, by omega⟩
  rw [ite_eq_left ((pncSmall_iff n).2 hn)]
  obtain ⟨fy, vy⟩ := cvt64_small hn
  exact pcMag_nf hI E
    (pcAc_nf_ref _ hI hDL hD hRn hLin
      (fun ax y hx hpos fy hy0 hm => pxIR_nf _ ax y hx hpos fy hy0 hm) href)
    hx hpos fy ⟨n.toInt, vy, hn1, hn2⟩

end Mathri.Pow
