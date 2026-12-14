/-
**The binary64 `cosh_in` keeps its promise** (`coshInFnG_spec`, axiom `Mathri.TMD.cosh_in_tmd`):
`Mathri.Sinh.hypInFnG_main` on the paths of `Mathri.Sinh.F64.IN.CoshPath`, the exceptions by their
stated ends (`Mathri.F64.truncOK_of_adjW`), `[1, succ 1]` below `2^-26`
(`Mathri.Sinh.cosh_tiny_encl`), the largest finite binary64 from the overflow word on
(`Mathri.Sinh.maxF_truncOK`).
-/
module

public import Mathri.Sinh.F64.IN.CoshFn
public import Mathri.Sinh.F64.IN.Promise
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.IN.CoshPath
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.IN.Big
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- A binary64 with a clear sign bit is its own magnitude. -/
theorem abs_of_word {a : Binary64} (h : ExecFloat.Binary.toNatBits a < 2 ^ 63) :
    ExecFloat.Binary.abs a = a := by
  rw [abs_eq_word, Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The magnitude of a binary64 with a clear sign bit is its value. -/
theorem abs_val_of_word {a : Binary64} (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63) :
    |val a| = val a := by
  have := val_abs fa
  rw [abs_of_word h63] at this
  exact this.symm

/-- The exceptions of `cosh_in` are consecutive pairs of positive binary64 words. -/
theorem coshInHard_adj : ∀ h ∈ Mathri.TMD.coshInHard, adjW h.2.1 h.2.2 = true ∧ zW h.2.1 h.2.2 < 2 ^ 64 ∧ h.1 < 2 ^ 64 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- **The accurate path of `cosh_in` with its exceptions** truncates `cosh a` strictly. -/
theorem chInAccIR_ok {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) (ρ : Env [.u64, .f64, .f64, .u64, .u64, .f64]) (a : Binary64)
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) (fa : Fin64 a)
    (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wHiCh64.toNat) :
    TruncOK ((chInAccIR I D).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.cosh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hwa : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 a)
  cases ρ with
  | cons w ρ' =>
  rw [Lin.word_cons_zero] at hw
  subst hw
  unfold chInAccIR
  simp only [Exp.evalP, Env.get]
  refine excIR_eval _ (fun r => TruncOK r (Real.cosh (val a))) _ _ _ _ _ _ ?_ ?_ ?_
  · intro p hp _ hpa
    simp only [Exp.evalP, BitVec.xor_zero]
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hadj, hz, -⟩ := coshInHard_adj h hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    have ea : a = ExecFloat.Binary.ofNatBits h.1 := by
      rw [← hpa, hwa, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨h1, h2⟩ := Mathri.TMD.cosh_in_tmd.2 h hh
    rw [← ea] at h1 h2
    exact truncOK_of_adjW hadj h1 h2
  · intro hne
    have ha := abs_of_word h63
    have hne' : ∀ h ∈ Mathri.TMD.coshInHard, ExecFloat.Binary.toNatBits a % 2 ^ 63 ≠ h.1 := by
      intro h hh he
      exact hne (h.1, zW h.2.1 h.2.2) (List.mem_map.2 ⟨h, hh, rfl⟩) (by rw [hwa, ← hm, he])
    obtain ⟨hok, htr⟩ := chAccPathIn_spec hI hD fa (by
        rw [hm]; exact not_lt.2 (by simpa [wTinyIn64] using ht))
      (by rw [hm]; have : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl; omega) hne'
    rw [hm] at hok htr
    rw [chAccInCall_eval _ hI hL _ hok]; exact htr
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact (coshInHard_adj h hh).2.2

set_option maxRecDepth 10000 in
/-- **The fast path of `cosh_in`** returns a non-finite value or a strict truncation. -/
theorem chInFastK_ok {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker) (hsq : SqGood sq)
    (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (_ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wHiCh64.toNat) :
    ¬ Fin64 (chInFastK ker sq a) ∨ TruncOK (chInFastK ker sq a) (Real.cosh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have ha := abs_of_word h63
  unfold chInFastK
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
  have hmid : wMidCh64.toNat = 0x403a000000000000 := rfl
  have hhi : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
  split_ifs with h
  · have := chInMid_ok hK fa (by rw [hm]; omega)
    rwa [ha] at this
  · have := chInBig_ok hK hsq fa (by rw [hm]; omega) (by rw [hm]; omega)
    rwa [ha] at this

/-- From the overflow word on, the largest finite binary64 truncates `cosh a` strictly. -/
theorem chInBig_trunc (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (hb : wHiCh64.toNat ≤ ExecFloat.Binary.toNatBits a) :
    TruncOK (ExecFloat.Binary.ofNatBits (0x7fefffffffffffff#64).toNat : Binary64) (Real.cosh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hhi : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
  exact maxF_truncOK (cosh_ge_of_word fa (by rw [hm]; omega))

set_option maxRecDepth 100000 in
/-- **`cosh_in` keeps its promise**, on any kernel and `lo` that the fast paths admit. -/
theorem coshInFnG_spec {kerIR : Ker64IR} {ker : Ker64}
    {lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64} {sq : Binary64 → Binary64}
    (hf : HypFastIR (chInFastIR kerIR lo) (chInFastK ker sq)) (hK : ChKerGood ker) (hsq : SqGood sq)
    {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    (name : String) :
    CoshSpec64In (coshInFnG kerIR lo I D name).run := by
  have hrun := hypInFnG_run (odd := false) (tinyW := wTinyIn64) (bigW := wHiCh64)
    (bigC := 0x7fefffffffffffff#64) (tiny := chInTinyIR) (inf := chInInfIR) (acc := chInAccIR I D) hf name
  unfold coshInFnG
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · by_cases ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · exact hypInFnG_main hf (f := Real.cosh) (fun t => by simp [Real.cosh_neg])
        (chInFastK_ok hK hsq) (chInAccIR_ok hI hD hL) chInBig_trunc name hx ht
    · have hfw := (fin_iff_word64 x).1 hx
      have hw := toNatBits_lt64 x
      have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
      have hab := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 (by omega)
      rw [wordAbs_tinyIn] at hab
      rw [hrun x]
      have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
        rw [show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; omega
      have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyIn64.toNat := by omega
      simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
      simp only [chInTinyIR, Exp.evalP, Env.get, endsSIR_eval]
      exact cosh_tiny_encl hx hab
  · rw [hrun]; unfold inf64; simp +decide [chInInfIR, Exp.evalP]
  · rw [hrun]; unfold inf64 ninf64; simp +decide [chInInfIR, Exp.evalP]
  · have hn := sp64_nan_word hx
    rw [hrun x]
    have c1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
      rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
    have c2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000001#64).toNat := by
      rw [show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl]; omega
    simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
    exact ⟨by decide, by decide⟩

end Mathri.Sinh
