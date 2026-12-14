/-
**The binary64 `sinh_in` keeps its promise** (`sinhInFnG_spec`, axiom `Mathri.TMD.sinh_in_tmd`):
`Mathri.Sinh.hypInFnG_main` (odd) on the paths of `Mathri.Sinh.F64.IN.SinhPath` and
`SinhAccPath`, the exceptions by their stated ends (`Mathri.F64.truncOK_of_adjW`), `[x, succ x]`
below `2^-26` (`Mathri.Sinh.sinh_tiny_encl`), the largest finite binary64 from the overflow word on
(`Mathri.Sinh.maxF_truncOK`).
-/
module

public import Mathri.Sinh.F64.IN.SinhFn
public import Mathri.Sinh.F64.IN.Promise
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.IN.CoshSpec
import Mathri.Sinh.F64.IN.CoshPath
import Mathri.Sinh.F64.IN.SinhPath
import Mathri.Sinh.F64.IN.SinhAccPath
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.SinhSpec
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The exceptions of `sinh_in` are consecutive pairs of positive binary64 words. -/
theorem sinhInHard_adj : ∀ h ∈ Mathri.TMD.sinhInHard, adjW h.2.1 h.2.2 = true ∧ zW h.2.1 h.2.2 < 2 ^ 64 ∧ h.1 < 2 ^ 64 := by
  decide +kernel

/-- `accIR2` on abstract paths: the exceptions on the word twice on top. -/
theorem accIR2_eval {hard : List (ℕ × ℕ)} {cut : BitVec 64} {S B : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    (w : BitVec 64) (ρ : Env [.f64, .f64, .u64, .u64, .f64]) :
    (accIR2 hard cut S B).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
      (excIR (.word 0#64) hard (.ite (.ult (.var .zero) (.word cut)) (S _) (B _))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons w ρ)) := rfl

/-- The choice between abstract paths. -/
theorem ite_cut_eval {cut : BitVec 64} {Γ : List Ty} {S B : Exp (.u64 :: Γ) .f64}
    (w : BitVec 64) (ρ : Env Γ) :
    (Exp.ite (.ult (.var .zero) (.word cut)) S B).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
      if w.toNat < cut.toNat then S.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ)
      else B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) := by
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

set_option maxRecDepth 10000 in
/-- **The accurate paths of `sinh_in` with its exceptions** truncate `sinh a` strictly. -/
theorem shInAccIR_ok {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) (ρ : Env [.u64, .f64, .f64, .u64, .u64, .f64]) (a : Binary64)
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) (fa : Fin64 a)
    (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wHiCh64.toNat) :
    TruncOK ((shInAccIR I D).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.sinh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hwa : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 a)
  have hva := abs_val_of_word fa h63
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  have hhi : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
  cases ρ with
  | cons w ρ' =>
  rw [Lin.word_cons_zero] at hw
  rw [hw]
  unfold shInAccIR
  rw [accIR2_eval]
  refine excIR_eval _ (fun r => TruncOK r (Real.sinh (val a))) _ _ _ _ _ _ ?_ ?_ ?_
  · intro p hp _ hpa
    simp only [Exp.evalP, BitVec.xor_zero]
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hadj, hz, -⟩ := sinhInHard_adj h hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    have ea : a = ExecFloat.Binary.ofNatBits h.1 := by
      rw [← hpa, hwa, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨h1, h2⟩ := Mathri.TMD.sinh_in_tmd.2 h hh
    rw [← ea] at h1 h2
    exact truncOK_of_adjW hadj h1 h2
  · intro hne
    have hne' : ∀ h ∈ Mathri.TMD.sinhInHard, ExecFloat.Binary.toNatBits a % 2 ^ 63 ≠ h.1 := by
      intro h hh he
      exact hne (h.1, zW h.2.1 h.2.2) (List.mem_map.2 ⟨h, hh, rfl⟩) (by rw [hwa, ← hm, he])
    rw [ite_cut_eval]
    split_ifs with hs
    · rw [hwa, show wPolyShCR.toNat = 0x3fb0000000000000 from rfl] at hs
      obtain ⟨hE1, hE2, htr⟩ := shAccSPathIn_spec fa (by rw [hm]; omega) (by rw [hm]; omega) hne'
      rw [hm] at hE1 hE2 htr
      rw [shAccSInCall_eval _ _ (by rw [hwa]; exact hE1) (by rw [hwa]; exact hE2), hwa, ← hva]
      exact htr
    · rw [hwa, show wPolyShCR.toNat = 0x3fb0000000000000 from rfl] at hs
      obtain ⟨hok, htr⟩ := shAccBPathIn_spec hI hD fa (by rw [hm]; omega) (by rw [hm]; omega) hne'
      rw [hm] at hok htr
      rw [shAccBInCall_eval _ hI hL _ hok, ← hva]
      exact htr
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact (sinhInHard_adj h hh).2.2

set_option maxRecDepth 10000 in
/-- **The fast path of `sinh_in`** returns a non-finite value or a strict truncation. -/
theorem shInFastK_ok {ker : Ker64} {sq : Binary64 → Binary64} (hK : ChKerGood ker) (hsq : SqGood sq)
    (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wHiCh64.toNat) :
    ¬ Fin64 (shInFastK ker sq a) ∨ TruncOK (shInFastK ker sq a) (Real.sinh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have ha := abs_of_word h63
  have hva := abs_val_of_word fa h63
  unfold shInFastK
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
  have hpoly : wPolyShCR.toNat = 0x3fb0000000000000 := rfl
  have hmid : wMidCh64.toNat = 0x403a000000000000 := rfl
  have hhi : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  split_ifs with h1 h2
  · have := shInPoly_ok fa (by rw [hm]; omega) (by rw [hm]; omega)
    rwa [ha, hva] at this
  · have := shInMid_ok hK fa (by rw [hm]; omega) (by rw [hm]; omega)
    rwa [ha, hva] at this
  · have := shInBig_ok hK hsq fa (by rw [hm]; omega) (by rw [hm]; omega)
    rwa [ha, hva] at this

/-- From the overflow word on, the largest finite binary64 truncates `sinh a` strictly. -/
theorem shInBig_trunc (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (hb : wHiCh64.toNat ≤ ExecFloat.Binary.toNatBits a) :
    TruncOK (ExecFloat.Binary.ofNatBits (0x7fefffffffffffff#64).toNat : Binary64) (Real.sinh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hhi : wHiCh64.toNat = 0x408633ce8fb9f87e := rfl
  have := sinh_ge_of_word fa (by rw [hm]; omega)
  rw [abs_val_of_word fa h63] at this
  exact maxF_truncOK this

set_option maxRecDepth 100000 in
/-- **`sinh_in` keeps its promise**, on any kernel and `lo` that the fast paths admit. -/
theorem sinhInFnG_spec {kerIR : Ker64IR} {ker : Ker64}
    {lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64} {sq : Binary64 → Binary64}
    (hf : HypFastIR (shInFastIR kerIR lo) (shInFastK ker sq)) (hK : ChKerGood ker) (hsq : SqGood sq)
    {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    (name : String) :
    SinhSpec64In (sinhInFnG kerIR lo I D name).run := by
  have hrun := hypInFnG_run (odd := true) (tinyW := wTinyIn64) (bigW := wHiCh64)
    (bigC := 0x7fefffffffffffff#64) (tiny := shInTinyIR) (inf := shInInfIR) (acc := shInAccIR I D) hf name
  unfold sinhInFnG
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · exact hypInFnG_main hf (f := Real.sinh) (fun t => by simp [Real.sinh_neg])
        (shInFastK_ok hK hsq) (shInAccIR_ok hI hD hL) shInBig_trunc name hx ht
    · have hfw := (fin_iff_word64 x).1 hx
      have hw := toNatBits_lt64 x
      have hab := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 (by omega)
      rw [wordAbs_tinyIn] at hab
      rw [hrun x]
      have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
        rw [show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; omega
      have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyIn64.toNat := by omega
      simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
      simp only [shInTinyIR, Exp.evalP, Env.get, endsSIR_eval]
      exact sinh_tiny_encl hx hab
  · rw [hrun]; unfold inf64; simp +decide [shInInfIR, Exp.evalP]
  · rw [hrun]; unfold ninf64; simp +decide [shInInfIR, Exp.evalP]
  · have hn := sp64_nan_word hx
    rw [hrun x]
    have c1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
      rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
    have c2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000001#64).toNat := by
      rw [show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl]; omega
    simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · have hz := mag_zero hx h0
    have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat hz
      rwa [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)] at this
    rw [hrun x]
    have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
      rw [hz']; decide
    have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyIn64.toNat := by rw [hz', htw]; norm_num
    simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
    simp only [shInTinyIR, Exp.evalP, Env.get, endsSIR_eval]
    rw [endsSF_zero_mag x hz]

end Mathri.Sinh
