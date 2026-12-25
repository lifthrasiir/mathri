/-
The paths of the binary64 `tanh_in` on a positive `a` with `2^-26 ≤ a`: the fast paths return a
non-finite value or a strict truncation of `tanh a` (`thInFast_ok`: the polynomial path below `1/8`,
the exp path up to `19`); the accurate path behind the exceptions of `Mathri.TMD.tanhInHard`
truncates it strictly (`thInAccIR_ok`), as does `1 - 2^-53` from `19` on (`thInBig_trunc`).
-/
module

public import Mathri.Sinh.F64.IN.TanhFn
public import Mathri.Sinh.F64.IN.TanhAcc
public import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.IN.SinhSpec
import Mathri.Sinh.F64.IN.CoshSpec
import Mathri.Sinh.F64.IN.CoshPath
import Mathri.Sinh.F64.IN.Big
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The exceptions of `tanh_in` are consecutive pairs of positive binary64 words. -/
theorem tanhInHard_adj : ∀ h ∈ Mathri.TMD.tanhInHard,
    adjW h.2.1 h.2.2 = true ∧ zW h.2.1 h.2.2 < 2 ^ 64 ∧ h.1 < 2 ^ 64 := by
  decide +kernel

private theorem wordAbs_thPoly : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num

private theorem wordAbs_thBig : wordAbs 0x4033000000000000 = 19 := by unfold wordAbs; norm_num

set_option maxRecDepth 10000 in
/-- **The fast path of `tanh_in`** returns a non-finite value or a strict truncation, around any
kernel, polynomial path and remainder that keep their promises. -/
theorem thInFast_ok {ker : Ker64} (hK : ChKerGood ker) {poly : Binary64 → Binary64}
    (hpoly : ∀ a : Binary64, Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 1 / 8 →
      ¬ Fin64 (poly a) ∨ TruncOK (poly a) (Real.tanh (val a)))
    {dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64} (hdv : ThDivInGood dv)
    (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wThBigIn.toNat) :
    ¬ Fin64 (thInFastK ker poly dv a) ∨ TruncOK (thInFastK ker poly dv a) (Real.tanh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hva := abs_val_of_word fa h63
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  have hbw : wThBigIn.toNat = 0x4033000000000000 := rfl
  have ha1 := word_ge fa (c := 0x3e50000000000000) (by norm_num) (by rw [hm]; omega)
  rw [wordAbs_tinyIn, hva] at ha1
  unfold thInFastK
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a),
    show wThPolyIn.toNat = 0x3fc0000000000000 from rfl]
  split_ifs with hs
  · have ha2 := (word_cmp fa (c := 0x3fc0000000000000) (by norm_num)).1 (by rw [hm]; exact hs)
    rw [wordAbs_thPoly, hva] at ha2
    exact hpoly a fa (le_trans (by norm_num) ha1) ha2
  · have ha2 := word_ge fa (c := 0x3fc0000000000000) (by norm_num) (by rw [hm]; exact hs)
    rw [wordAbs_thPoly, hva] at ha2
    have ha3 := (word_cmp fa (c := 0x4033000000000000) (by norm_num)).1 (by rw [hm]; omega)
    rw [wordAbs_thBig, hva] at ha3
    have h20 : val a ≤ 20 := by linarith only [ha3]
    obtain ⟨fm, vm⟩ := th_m fa (by rw [hva]; linarith only [ha3])
    have kb := th_kb ha2 h20
    have kp := hK _ fm (by rw [vm]; exact kb.1) (by rw [vm]; exact kb.2)
    rw [vm] at kp
    exact thExpInK_spec hdv ha2 h20 kp

/-- From `19` on, `1 - 2^-53` truncates `tanh a` strictly. -/
theorem thInBig_trunc (a : Binary64) (fa : Fin64 a) (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (hb : wThBigIn.toNat ≤ ExecFloat.Binary.toNatBits a) :
    TruncOK (ExecFloat.Binary.ofNatBits (0x3fefffffffffffff#64).toNat : Binary64) (Real.tanh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hbw : wThBigIn.toNat = 0x4033000000000000 := rfl
  have ha := word_ge fa (c := 0x4033000000000000) (by norm_num) (by rw [hm]; omega)
  rw [wordAbs_thBig, abs_val_of_word fa h63] at ha
  obtain ⟨h1, h2⟩ := tanh_ge19 ha
  exact pred1_truncOK h1 h2

/-- The exponential's word: `-(a + a)` from the word of `a`, on an abstract rest. -/
private theorem let_m_eval {Γ : List Ty} (C : Exp (.u64 :: .u64 :: Γ) .f64) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.let_ "um" (.bits64 (.neg64 (.add64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0))))) C).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
    C.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-((ExecFloat.Binary.ofNatBits w.toNat : Binary64) +
        ExecFloat.Binary.ofNatBits w.toNat)))) (.cons w ρ)) := rfl

set_option maxRecDepth 10000 in
/-- **The accurate path of `tanh_in` with its exceptions** truncates `tanh a` strictly. -/
theorem thInAccIR_ok {I : ℕ} (hI : AE64Inst I) {E : A64Data} (hE : A64DataOK E = true)
    (hEL : A64LinOK E = true) {D : Mathri.Atan.ArcAccData} (hD : Mathri.Atan.ArcAccInst D)
    (hL : Mathri.Atan.ArcLinOK D = true) (ρ : Env [.u64, .f64, .f64, .u64, .u64, .f64]) (a : Binary64)
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) (fa : Fin64 a)
    (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63)
    (ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits a)
    (hb : ExecFloat.Binary.toNatBits a < wThBigIn.toNat) :
    TruncOK ((thInAccIR I E D).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Real.tanh (val a)) := by
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a := Nat.mod_eq_of_lt h63
  have hwa : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat = ExecFloat.Binary.toNatBits a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 a)
  have hva := abs_val_of_word fa h63
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  have hbw : wThBigIn.toNat = 0x4033000000000000 := rfl
  have ha1 := word_ge fa (c := 0x3e50000000000000) (by norm_num) (by rw [hm]; omega)
  rw [wordAbs_tinyIn, hva] at ha1
  cases ρ with
  | cons w ρ' =>
  rw [Lin.word_cons_zero] at hw
  rw [hw]
  unfold thInAccIR
  rw [accIR2_eval]
  refine excIR_eval _ (fun r => TruncOK r (Real.tanh (val a))) _ _ _ _ _ _ ?_ ?_ ?_
  · intro p hp _ hpa
    simp only [Exp.evalP, BitVec.xor_zero]
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hadj, hz, -⟩ := tanhInHard_adj h hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    have ea : a = ExecFloat.Binary.ofNatBits h.1 := by
      rw [← hpa, hwa, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨h1, h2⟩ := Mathri.TMD.tanh_in_tmd.2 h hh
    rw [← ea] at h1 h2
    exact truncOK_of_adjW hadj h1 h2
  · intro hne
    have hne' : ∀ h ∈ Mathri.TMD.tanhInHard, ExecFloat.Binary.toNatBits a ≠ h.1 := by
      intro h hh he
      exact hne (h.1, zW h.2.1 h.2.2) (List.mem_map.2 ⟨h, hh, rfl⟩) (by rw [hwa, he])
    rw [ite_cut_eval]
    split_ifs with hs
    · rw [hwa, show wThPolyIn.toNat = 0x3fc0000000000000 from rfl] at hs
      have ha2 := (word_cmp fa (c := 0x3fc0000000000000) (by norm_num)).1 (by rw [hm]; exact hs)
      rw [wordAbs_thPoly, hva] at ha2
      exact thAccSerIn_spec _ I E hD hL fa h63 ha1 ha2 hne' _
    · rw [hwa, show wThPolyIn.toNat = 0x3fc0000000000000 from rfl] at hs
      have ha2 := word_ge fa (c := 0x3fc0000000000000) (by norm_num) (by rw [hm]; exact hs)
      rw [wordAbs_thPoly, hva] at ha2
      have ha3 := (word_cmp fa (c := 0x4033000000000000) (by norm_num)).1 (by rw [hm]; omega)
      rw [wordAbs_thBig, hva] at ha3
      rw [let_m_eval, hwa, ExecFloat.Binary.ofNatBits_toNatBits]
      exact thAccExpIn_spec _ hI hE hEL hD hL fa ha2 ha3 hne' _
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact (tanhInHard_adj h hh).2.2

end Mathri.Sinh
