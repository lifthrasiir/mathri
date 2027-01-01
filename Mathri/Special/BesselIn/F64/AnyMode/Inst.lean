/-
What `mathri_i0_p0`, `mathri_i1_p0`, `mathri_i2_p0`, `mathri_i0e_p0` and `mathri_i1e_p0` with FMA run outside round-to-nearest (`Mathri.TryMode`; docs/besselin.md).
-/
module

public import Mathri.Special.BesselIn.F64.AnyMode.Scaled
public import Mathri.Special.BesselIn.F64.P0.Inst
public import Mathri.Special.BesselIn.F64.Promise
public import Mathri.Promise.Try
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.BesselIn.F64.AnyMode.Run
import Mathri.Special.BesselIn.F64.AnyMode.Cert
import Mathri.Special.BesselIn.F64.AnyMode.Spec
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Special.BesselI Mathri.Special.BesselI.F64 Mathri.Special.BesselIn.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn)

/-- The table of `exp`. -/
def E : List (BitVec 64) := Exp2.F64.AnyMode.Data.T512

private theorem tm0 : TabM Data.T0 0 := ⟨P0.Inst.tab0, Cert.rows0, Cert.rows0Far⟩
private theorem tm1 : TabM Data.T1 1 := ⟨P0.Inst.tab1, Cert.rows1, Cert.rows1Far⟩
private theorem tm2 : TabM Data.T2 2 := ⟨P0.Inst.tab2, Cert.rows2, Cert.rows2Far⟩

/-- What the C entry does is `tryF`. -/
private theorem try_eq (f g : Fn1D) (m : Mode) {G : Binary64 → Binary64} (h : ∀ x, g.runM m x = G x) :
    (Kind.runTry .f64 f g m : Binary64 → Binary64) = tryF m f.run G := by
  funext x
  rw [← show g.runM m = G from funext h]; rfl

private theorem iM_nan (m : Mode) (T : List (BitVec 64)) (n : ℕ) (x : Binary64) (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (iM m T E n x) = true := by
  have h := nanW hx
  have h' : (bw x &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by rw [absU]; exact Nat.mod_lt _ (by norm_num)
  have e1 : wT.toNat < wInf.toNat := by decide
  have e2 : w680.toNat < wInf.toNat := by decide
  have hT : ¬ (bw x &&& 0x7fffffffffffffff#64).toNat < wT.toNat := by omega
  unfold iM
  dsimp only
  rw [ite_eq_right (mt (win (by decide)).1 (by omega))]
  unfold edgeM
  dsimp only
  rw [topW_nan h h']
  simp only [ite_eq_right hT]
  split_ifs
  · exact nanOfW
  · rw [sgnU]; split_ifs <;> decide +kernel
  · exact nanOfW

private theorem iM_inf (m : Mode) (T : List (BitVec 64)) (n : ℕ) {s : Binary64} (hs : s = inf64 ∨ s = ninf64) :
    iM m T E n s = if n = 1 then ofW (wInf ||| (bw s &&& wSgn)) else ofW wInf := by
  have e : topW wInf = wInf := by decide
  have hT : ¬ wInf.toNat < wT.toNat := by decide
  unfold iM
  dsimp only
  rw [infU hs, ite_eq_right (mt (win (by decide)).1 (by decide))]
  unfold edgeM
  dsimp only
  rw [infU hs, e]
  simp only [ite_eq_right hT]
  split_ifs <;> first | rfl | omega

private theorem i1M_zero (m : Mode) (T : List (BitVec 64)) (x : Binary64) (fx : Fin64 x) (h0 : val x = 0) : iM m T E 1 x = x := by
  have hz := sp64_zero fx h0
  have hl := toNatBits_lt64 x
  have u : bw x &&& 0x7fffffffffffffff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [absU, hz]; rfl)
  unfold iM
  dsimp only
  rw [u, ite_eq_right (mt (win (by decide)).1 (by decide))]
  unfold edgeM
  dsimp only
  rw [u, ite_eq_right one_ne_zero, ite_eq_left rfl, ite_eq_left (by decide), ofW_bw]
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
  rcases this with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> decide +kernel
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> decide +kernel

private theorem hE : anyTabOK E = true := Exp2.F64.AnyMode.Data.tab512OK

/-- `i0` in every mode. -/
theorem i0_try (m : Mode) (hm : m.InC) :
    I0Spec64 (Kind.runTry .f64 P0.Inst.i0_p0.fn (anyI "i0_any" Data.T0 E 0 "mathri_i0_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyI_runM _ _ _ _ _ m)]
  exact ⟨try_near P0.Inst.i0_p0.sound.1 fun h _ fx => iM_near hE (directed hm h) (by norm_num) tm0 fx,
    try_ends P0.Inst.i0_p0.sound.2 (iM_nan m _ 0) (iM_inf m _ 0 (.inl rfl)) (iM_inf m _ 0 (.inr rfl))⟩

/-- `i1` in every mode. -/
theorem i1_try (m : Mode) (hm : m.InC) :
    I1Spec64 (Kind.runTry .f64 P0.Inst.i1_p0.fn (anyI "i1_any" Data.T1 E 1 "mathri_i1_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyI_runM _ _ _ _ _ m)]
  exact ⟨try_near P0.Inst.i1_p0.sound.1 fun h _ fx => iM_near hE (directed hm h) (by norm_num) tm1 fx,
    try_ends P0.Inst.i1_p0.sound.2.1 (iM_nan m _ 1) ((iM_inf m _ 1 (.inl rfl)).trans (by decide +kernel))
      ((iM_inf m _ 1 (.inr rfl)).trans (by decide +kernel)), try_zero P0.Inst.i1_p0.sound.2.2 (i1M_zero m _)⟩

/-- `i2` in every mode. -/
theorem i2_try (m : Mode) (hm : m.InC) :
    I2Spec64 (Kind.runTry .f64 P0.Inst.i2_p0.fn (anyI "i2_any" Data.T2 E 2 "mathri_i2_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyI_runM _ _ _ _ _ m)]
  exact ⟨try_near P0.Inst.i2_p0.sound.1 fun h _ fx => iM_near hE (directed hm h) (by norm_num) tm2 fx,
    try_ends P0.Inst.i2_p0.sound.2 (iM_nan m _ 2) (iM_inf m _ 2 (.inl rfl)) (iM_inf m _ 2 (.inr rfl))⟩

private theorem ieM_nan (m : Mode) (T : List (BitVec 64)) (n : ℕ) (x : Binary64) (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ieM m T n x) = true := by
  have h := nanW hx
  have e1 : wTe.toNat < wInf.toNat := by decide
  unfold ieM
  dsimp only
  rw [ite_eq_right (mt (win (by decide)).1 (by omega))]
  simp only [ite_eq_right (show ¬ (bw x &&& 0x7fffffffffffffff#64).toNat < wTe.toNat by omega),
    ite_eq_right (show ¬ (bw x &&& 0x7fffffffffffffff#64).toNat < wInf.toNat + 1 by omega), ite_self]
  exact nanOfW

private theorem ieM_inf (m : Mode) (T : List (BitVec 64)) (n : ℕ) {s : Binary64} (hs : s = inf64 ∨ s = ninf64) :
    ieM m T n s = if n = 0 then ofW 0#64 else ofW (bw s &&& wSgn) := by
  unfold ieM
  dsimp only
  rw [infU hs, ite_eq_right (mt (win (by decide)).1 (by decide))]
  simp only [ite_eq_right (show ¬ wInf.toNat < wTe.toNat by decide), ite_eq_left (Nat.lt_succ_self wInf.toNat)]

private theorem i1eM_zero (m : Mode) (T : List (BitVec 64)) (x : Binary64) (fx : Fin64 x) (h0 : val x = 0) : ieM m T 1 x = x := by
  have hz := sp64_zero fx h0
  have hl := toNatBits_lt64 x
  have u : bw x &&& 0x7fffffffffffffff#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [absU, hz]; rfl)
  unfold ieM
  dsimp only
  rw [u, ite_eq_right (mt (win (by decide)).1 (by decide)), ite_eq_right one_ne_zero, ite_eq_left (by decide), ofW_bw]
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
  rcases this with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> decide +kernel
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; cases m <;> decide +kernel

/-- `i0e` in every mode. -/
theorem i0e_try (m : Mode) (hm : m.InC) :
    I0eSpec64 (Kind.runTry .f64 P0.Inst.i0e_p0.fn (anyE "i0e_any" Data.T0 0 "mathri_i0e_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyE_runM _ _ _ _ m)]
  exact ⟨try_near P0.Inst.i0e_p0.sound.1 fun h _ fx => .inr (i0eM_near (directed hm h) tm0 fx),
    try_ends P0.Inst.i0e_p0.sound.2 (ieM_nan m _ 0) ((ieM_inf m _ 0 (.inl rfl)).trans (by decide +kernel))
      ((ieM_inf m _ 0 (.inr rfl)).trans (by decide +kernel))⟩

/-- `i1e` in every mode. -/
theorem i1e_try (m : Mode) (hm : m.InC) :
    I1eSpec64 (Kind.runTry .f64 P0.Inst.i1e_p0.fn (anyE "i1e_any" Data.T1 1 "mathri_i1e_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyE_runM _ _ _ _ m)]
  exact ⟨try_near P0.Inst.i1e_p0.sound.1 fun h _ fx => .inr (i1eM_near (directed hm h) tm1 fx),
    try_ends P0.Inst.i1e_p0.sound.2.1 (ieM_nan m _ 1) ((ieM_inf m _ 1 (.inl rfl)).trans (by decide +kernel))
      ((ieM_inf m _ 1 (.inr rfl)).trans (by decide +kernel)), try_zero P0.Inst.i1e_p0.sound.2.2 (i1eM_zero m _)⟩

/-- What `mathri_i0_p0` runs outside round-to-nearest. -/
def i0Try : TryMode :=
  ⟨i0, fun g _ => fun
      | .cr => False
      | .p n => I0Spec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofI0 P0.Inst.i0_p0, anyI "i0_any" Data.T0 E 0 "mathri_i0_p0_any", i0_try,
    "Mathri.Special.BesselIn.F64.AnyMode.i0_try"⟩

/-- What `mathri_i1_p0` runs outside round-to-nearest. -/
def i1Try : TryMode :=
  ⟨i1, fun g _ => fun
      | .cr => False
      | .p n => I1Spec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofI1 P0.Inst.i1_p0, anyI "i1_any" Data.T1 E 1 "mathri_i1_p0_any", i1_try,
    "Mathri.Special.BesselIn.F64.AnyMode.i1_try"⟩

/-- What `mathri_i2_p0` runs outside round-to-nearest. -/
def i2Try : TryMode :=
  ⟨i2, fun g _ => fun
      | .cr => False
      | .p n => I2Spec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofI2 P0.Inst.i2_p0, anyI "i2_any" Data.T2 E 2 "mathri_i2_p0_any", i2_try,
    "Mathri.Special.BesselIn.F64.AnyMode.i2_try"⟩

/-- What `mathri_i0e_p0` runs outside round-to-nearest. -/
def i0eTry : TryMode :=
  ⟨i0e, fun g _ => fun
      | .cr => False
      | .p n => I0eSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofI0e P0.Inst.i0e_p0, anyE "i0e_any" Data.T0 0 "mathri_i0e_p0_any", i0e_try,
    "Mathri.Special.BesselIn.F64.AnyMode.i0e_try"⟩

/-- What `mathri_i1e_p0` runs outside round-to-nearest. -/
def i1eTry : TryMode :=
  ⟨i1e, fun g _ => fun
      | .cr => False
      | .p n => I1eSpec64 g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofI1e P0.Inst.i1e_p0, anyE "i1e_any" Data.T1 1 "mathri_i1e_p0_any", i1e_try,
    "Mathri.Special.BesselIn.F64.AnyMode.i1e_try"⟩

end Mathri.Special.BesselIn.F64.AnyMode
