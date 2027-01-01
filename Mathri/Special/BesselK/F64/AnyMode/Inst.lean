/-
What `mathri_k0_p0`, `mathri_k1_p0`, `mathri_k0e_p0` and `mathri_k1e_p0` with FMA run outside round-to-nearest (`Mathri.TryMode`;
docs/besselk.md).
-/
module

public import Mathri.Special.BesselK.F64.AnyMode.Fn
public import Mathri.Special.BesselK.F64.P0.Inst
public import Mathri.Special.BesselK.F64.Promise
public import Mathri.Promise.Try
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Special.BesselK.F64.AnyMode.Cert
import Mathri.Special.BesselK.F64.AnyMode.Spec
import Mathri.Special.BesselIn.F64.AnyMode.Spec
import Mathri.Special.BesselIn.F64.Range
import Mathri.Log2.F64.AnyMode.Inst
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.BesselK.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Special.BesselI Mathri.Special.BesselI.F64 Mathri.Special.BesselK.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf)
open Mathri.Special.BesselIn.F64 (nanOfW wNaN)
open Mathri.Special.BesselIn.F64.AnyMode (tryF directed)
open Mathri.Log2.F64.Data (W)

/-- The table of `exp`. -/
def E : List (BitVec 64) := Exp2.F64.AnyMode.Data.T512

private theorem tm0 : TabM Data.T0 0 := ⟨P0.Inst.tab0, Cert.rows0, Cert.rows0Far⟩
private theorem tm1 : TabM Data.T1 1 := ⟨P0.Inst.tab1, Cert.rows1, Cert.rows1Far⟩
private theorem hE : anyTabOK E = true := Exp2.F64.AnyMode.Data.tab512OK

/-- What the C entry does is `tryF`. -/
private theorem try_eq (f g : Fn1D) (m : Mode) {G : Binary64 → Binary64} (h : ∀ x, g.runM m x = G x) :
    (Kind.runTry .f64 f g m : Binary64 → Binary64) = tryF m f.run G := by
  funext x
  rw [← show g.runM m = G from funext h]; rfl

/-- A program right for `x > 0` where it is not NaN, and NaN or 0 at the ends. -/
private theorem try_spec {R : ℝ → ℝ} {f g : Binary64 → Binary64} {m : Mode} (hf : Spec64 R f 0)
    (hg : m ≠ .nearest → ∀ x, Fin64 x → 0 < val x → ExecFloat.Binary.isNaN (g x) = true ∨ Close64 (g x) (R (val x)) 0)
    (hi : g inf64 = zero64) (hn : ∀ x, wInf.toNat < (bw x).toNat ∨ bw x &&& 0x7fffffffffffffff#64 = 0#64 → ExecFloat.Binary.isNaN (g x) = true) :
    Spec64 R (tryF m f g) 0 := by
  have same : ∀ x, ExecFloat.Binary.isNaN (g x) = true → tryF m f g x = f x := fun x h => by
    unfold tryF; rw [ite_eq_right (fun c => by rw [h] at c; exact absurd c.2 (by decide))]
  refine ⟨fun x fx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
  · unfold tryF
    split_ifs with h
    · rcases hg h.1 x fx h0 with c | c
      · rw [c] at h; exact absurd h.2 (by decide)
      · exact c
    · exact hf.1 x fx h0
  · rw [same x (hn x (.inl (nanU hx).1))]; exact hf.2.1 x hx
  · unfold tryF; rw [hi, hf.2.2.1, ite_self]
  · rw [same _ (hn _ (.inl (by decide +kernel)))]; exact hf.2.2.2.1
  · rw [same x (hn x (.inr (zeroU fx h0)))]; exact hf.2.2.2.2.1 x fx h0
  · rw [same x (hn x (.inl (negU fx h0).1))]; exact hf.2.2.2.2.2 x fx h0

private theorem bw_inf : bw inf64 = wInf := by decide +kernel
private theorem ofW_zero : ofW 0#64 = zero64 := by decide +kernel

private theorem kDM_inf (m : Mode) (T : List (BitVec 64)) {n : ℕ} (hn : n = 0 ∨ n = 1) : kDM m T E W n inf64 = zero64 := by
  unfold kDM edgeK
  dsimp only
  rw [bw_inf, ite_eq_right (by decide)]
  rcases hn with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left (by decide), ofW_zero]
  · rw [ite_eq_right one_ne_zero, ite_eq_right (by decide), ite_eq_left (by decide), ofW_zero]

private theorem keDM_inf (m : Mode) (T : List (BitVec 64)) {n : ℕ} (hn : n = 0 ∨ n = 1) : keDM m T W n inf64 = zero64 := by
  unfold keDM edgeKE
  dsimp only
  rw [bw_inf, ite_eq_right (by decide)]
  rcases hn with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, ofW_zero]
  · rw [ite_eq_right one_ne_zero, ite_eq_right (by decide), ite_eq_left rfl, ofW_zero]

/-- A word above that of `∞`, or of a zero, is in none of the windows. -/
private theorem out {u A B : BitVec 64} (h : wInf.toNat < u.toNat ∨ u &&& 0x7fffffffffffffff#64 = 0#64) (hA : 0 < A.toNat) (hAB : A.toNat ≤ B.toNat)
    (hB : B.toNat ≤ wInf.toNat + 1) : ¬ (u - A).toNat < (B - A).toNat := by
  rw [in_range hAB]
  have w : wInf.toNat = 9218868437227405312 := by decide
  rcases h with h | h
  · omega
  · have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at e
    change _ = 0 at e
    omega

private theorem kDM_nan (m : Mode) (T : List (BitVec 64)) {n : ℕ} (x : Binary64)
    (h : wInf.toNat < (bw x).toNat ∨ bw x &&& 0x7fffffffffffffff#64 = 0#64) : ExecFloat.Binary.isNaN (kDM m T E W n x) = true := by
  have i : wInf - wMx + 1#64 = (wInf + 1#64) - wMx := by decide
  unfold kDM edgeK
  dsimp only
  rw [i]
  simp only [ite_eq_right (out (A := wQ) (B := w600) h (by decide) (by decide) (by decide)),
    ite_eq_right (out (A := wMn) (B := w34) h (by decide) (by decide) (by decide)),
    ite_eq_right (out (A := wMn) (B := w60) h (by decide) (by decide) (by decide)),
    ite_eq_right (out (A := wMx) (B := wInf + 1#64) h (by decide) (by decide) (by decide)), ite_self]
  exact nanOfW

private theorem keDM_nan (m : Mode) (T : List (BitVec 64)) {n : ℕ} (x : Binary64)
    (h : wInf.toNat < (bw x).toNat ∨ bw x &&& 0x7fffffffffffffff#64 = 0#64) : ExecFloat.Binary.isNaN (keDM m T W n x) = true := by
  have i : ¬ bw x = wInf := fun e => by
    rw [e] at h; revert h; decide
  unfold keDM edgeKE
  dsimp only
  simp only [ite_eq_right (out (A := wQ) (B := wInf) h (by decide) (by decide) (by decide)),
    ite_eq_right (out (A := wMn) (B := w68) h (by decide) (by decide) (by decide)),
    ite_eq_right (out (A := w980) (B := w60) h (by decide) (by decide) (by decide)), ite_eq_right i, ite_self]
  exact nanOfW

/-- `k0` in every mode. -/
theorem k0_try (m : Mode) (hm : m.InC) :
    Spec64 (kR 0) (Kind.runTry .f64 P0.Inst.k0_p0.fn (anyK "k0_any" Data.T0 E W 0 "mathri_k0_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyK_runM _ _ _ _ _ _ m)]
  exact try_spec P0.Inst.k0_p0.sound (fun h _ fx h0 => kDM_near hE Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK (directed hm h)
    (by norm_num) tm0 fx h0) (kDM_inf m _ (.inl rfl)) (kDM_nan m _)

/-- `k1` in every mode. -/
theorem k1_try (m : Mode) (hm : m.InC) :
    Spec64 (kR 1) (Kind.runTry .f64 P0.Inst.k1_p0.fn (anyK "k1_any" Data.T1 E W 1 "mathri_k1_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyK_runM _ _ _ _ _ _ m)]
  exact try_spec P0.Inst.k1_p0.sound (fun h _ fx h0 => kDM_near hE Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK (directed hm h)
    (by norm_num) tm1 fx h0) (kDM_inf m _ (.inr rfl)) (kDM_nan m _)

/-- `k0e` in every mode. -/
theorem k0e_try (m : Mode) (hm : m.InC) :
    Spec64 (keR 0) (Kind.runTry .f64 P0.Inst.k0e_p0.fn (anyKE "k0e_any" Data.T0 W 0 "mathri_k0e_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyKE_runM _ _ _ _ _ m)]
  exact try_spec P0.Inst.k0e_p0.sound (fun h _ fx h0 => keDM_near Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK (directed hm h)
    (by norm_num) tm0 fx h0) (keDM_inf m _ (.inl rfl)) (keDM_nan m _)

/-- `k1e` in every mode. -/
theorem k1e_try (m : Mode) (hm : m.InC) :
    Spec64 (keR 1) (Kind.runTry .f64 P0.Inst.k1e_p0.fn (anyKE "k1e_any" Data.T1 W 1 "mathri_k1e_p0_any") m) 0 := by
  rw [try_eq _ _ m (anyKE_runM _ _ _ _ _ m)]
  exact try_spec P0.Inst.k1e_p0.sound (fun h _ fx h0 => keDM_near Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK (directed hm h)
    (by norm_num) tm1 fx h0) (keDM_inf m _ (.inr rfl)) (keDM_nan m _)

/-- What `mathri_k0_p0` runs outside round-to-nearest. -/
def k0Try : TryMode :=
  ⟨k0, fun g _ => fun
      | .cr => False
      | .p n => Spec64 (kR 0) g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofK0 P0.Inst.k0_p0, anyK "k0_any" Data.T0 E W 0 "mathri_k0_p0_any", k0_try,
    "Mathri.Special.BesselK.F64.AnyMode.k0_try"⟩

/-- What `mathri_k1_p0` runs outside round-to-nearest. -/
def k1Try : TryMode :=
  ⟨k1, fun g _ => fun
      | .cr => False
      | .p n => Spec64 (kR 1) g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofK1 P0.Inst.k1_p0, anyK "k1_any" Data.T1 E W 1 "mathri_k1_p0_any", k1_try,
    "Mathri.Special.BesselK.F64.AnyMode.k1_try"⟩

/-- What `mathri_k0e_p0` runs outside round-to-nearest. -/
def k0eTry : TryMode :=
  ⟨k0e, fun g _ => fun
      | .cr => False
      | .p n => Spec64 (keR 0) g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofK0e P0.Inst.k0e_p0, anyKE "k0e_any" Data.T0 W 0 "mathri_k0e_p0_any", k0e_try,
    "Mathri.Special.BesselK.F64.AnyMode.k0e_try"⟩

/-- What `mathri_k1e_p0` runs outside round-to-nearest. -/
def k1eTry : TryMode :=
  ⟨k1e, fun g _ => fun
      | .cr => False
      | .p n => Spec64 (keR 1) g n,
    fun _ a => by cases a <;> exact Iff.rfl, ofK1e P0.Inst.k1e_p0, anyKE "k1e_any" Data.T1 W 1 "mathri_k1e_p0_any", k1e_try,
    "Mathri.Special.BesselK.F64.AnyMode.k1e_try"⟩

end Mathri.Special.BesselK.F64.AnyMode
