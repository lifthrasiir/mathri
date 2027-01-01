/-
The directed modes of the binary64 `erfc` with FMA (docs/erfc.md): `Mathri.Erfc.erfcAnyDirFn` rounds `erfc x`, and
`Mathri.Erfc.erfcAnyPnFn` is faithful on the rows, where the programs behind them are right.
-/
module

public import Mathri.Erfc.F64.AnyMode.Fn
public import Mathri.Erfc.F64.AnyMode.NoFma.Check
public import Mathri.Erfc.F64.AnyMode.NoFma.Model
public import Mathri.Erfc.Spec
public import Mathri.Erfc.Promise
public import Mathri.Erf.F64.AnyMode.Red
public import Mathri.Promise.Alt64
import Mathri.Erf.F64.AnyMode.Spec
import Mathri.Erfc.F64.AnyMode.NoFma.Err
import Mathri.Erfc.F64.AnyMode.NoFma.Spec
import Mathri.Erfc.F64.Alt
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The pair of `erfc x` and the factor of the width. -/
def ncRow (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let am := bits64 x &&& 0x7fffffffffffffff#64
  let S := naS m am
  let z := sub64M m (f64w am.toNat) (sub64M m (f64w (S &&& 0xffffe00000000000#64).toNat) (f64w na8))
  let r := (S >>> 41).setWidth 32 &&& 0x7f0#32
  let p := rowKerM true m (rowW T r (rcR x r)) z (nfcZs x z)
  (p.1, p.2, ExecFloat.Binary.fma (f64w (rwAt T (rcR x r) 12)) (f64w nfEk) (f64w naE0) m)

/-- What `ncHeadIR` binds. -/
theorem ncHeadIR_evalM {Γ : List Ty} {t : Ty} (m : Mode) (b : Exp (.u64 :: .u64 :: .u64 :: .f64 :: Γ) t)
    (x : Binary64) (ρ : Env Γ) : (ncHeadIR b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      b.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (rcM x) (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x ρ)))) := rfl

theorem ncCondIR_evalM {Γ : List Ty} (m : Mode) (x : Binary64) (ρ : Env Γ) :
    ncCondIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (rcM x) (.cons (bits64 x &&& 0x7fffffffffffffff#64) ρ)) = decide (nfcCond x) := rfl

/-- The environment of `ncRowC`'s body. -/
theorem ncRowC_evalM {t : Ty} (m : Mode) (T : List (BitVec 64)) {x : Binary64} (h : nfcCond x)
    {Γ : List Ty} (ρ : Env Γ)
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) t) :
    (ncRowC T body).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (rcM x) (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) ρ))) =
      let am := bits64 x &&& 0x7fffffffffffffff#64
      let S := naS m am
      let z := sub64M m (f64w am.toNat) (sub64M m (f64w (S &&& 0xffffe00000000000#64).toNat) (f64w na8))
      let r := (S >>> 41).setWidth 32 &&& 0x7f0#32
      body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ncRow m T x).2.1 (.cons (ncRow m T x).1
        (.cons (nfcZs x z) (.cons z (.cons (rcR x r) (.cons r (.cons z (.cons S (.cons am
          (.cons (rcM x) (.cons am (.cons (bits64 x) ρ)))))))))))) := by
  unfold ncRowC
  simp only [Exp.evalM, Env.get, rowKerMIR_evalM, ncCondIR_evalM, decide_eq_true_eq, h, ite_true]
  rfl

/-! ## The pair -/

/-- **The rows' pair** is near `erfc x`. -/
theorem ncRow_near (m : Mode) {T : List (BitVec 64)} (hT : NfcRowsOK true T) {x : Binary64} (h : nfcCond x) :
    ∃ e B, B ≤ 1 / 2 ^ 55 ∧ NearDD (ncRow m T x).2.2 (ncRow m T x).1 (ncRow m T x).2.1 (erfc (val x)) e B := by
  obtain ⟨hx, hx0, r1, r2, r3⟩ := cond_range h
  unfold ncRow
  dsimp only
  set am := bits64 x &&& 0x7fffffffffffffff#64 with ham
  have hax : am.toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x
  obtain ⟨va, a0, j, hj, hJ, hd, fz0, vz0, gz0⟩ := nfc_red m r1 r2
  have av : val (f64w am.toNat) = |val x| := by
    have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [← hax]; unfold riLo at r1; omega
    rw [va, val_word hx h52, abs_mul, abs_of_pos (wordAbs_pos _), hax]
    split_ifs <;> simp
  obtain ⟨er, fz, vz⟩ := na_red m r1 r2 hj hJ hd (by rw [← vz0]; exact onGrid_val fz0)
  rw [er]
  set z := sub64M m (f64w am.toNat) (sub64M m (f64w (naS m am &&& 0xffffe00000000000#64).toNat) (f64w na8))
  have gz : ∃ k : ℤ, val z * 2 ^ 112 = k := by rw [vz, ← vz0]; exact gz0
  obtain ⟨fzs, vzs⟩ := zs_spec x fz
  have hz : |val z| ≤ 1 / 32 := by rw [vz]; exact hd
  have eja : (j : ℝ) / 16 + val z = |val x| := by rw [vz, av]; ring
  rcases ec_sign x with ⟨hs, -, hR, -⟩ | ⟨hs, -, hR, -⟩ <;> rw [hR]
  · rw [ite_eq_left hs] at vzs
    have hv := (val_word_sign x hx).1 hs
    have hj33 : j < 33 := by
      have h1 := (abs_le.1 hd).1
      have h2 := r3 hs
      rw [av] at h1
      have : (j : ℝ) < 34 := by linarith only [h1, h2]
      have h3 : j < 34 := by exact_mod_cast this
      rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h4 | h4
      · exact h4
      · rw [h4] at h1; push_cast at h1; linarith only [h1, h2]
    obtain ⟨C, hp, hk⟩ := hT.pos j hj33
    obtain ⟨e, B, hB, H⟩ := nfcCell_near true m (j := j) (naK_near m) (Or.inr rfl) hp hk fz hz gz fzs vzs
      (v := erfc (val x)) (by rw [eja, abs_of_nonneg hv]; unfold erfc; push_cast; ring)
      (by unfold erfc; exact (erf_bounds _).1)
    exact ⟨e, B, hB, H⟩
  · rw [ite_eq_right (by omega)] at vzs
    have hv := (val_word_sign x hx).2.1 hs
    obtain ⟨C, hp, hk⟩ := hT.neg j hj
    have ev : erfc (val x) = 1 + erf |val x| := by
      unfold erfc; rw [abs_of_nonpos hv, erf_neg]; ring
    obtain ⟨e, B, hB, H⟩ := nfcCell_near true m (j := j) (naK_near m) (Or.inl rfl) hp hk fz hz gz fzs vzs
      (v := erfc (val x)) (by rw [eja, ev]; push_cast; ring) (by rw [ev]; exact (erf_bounds _).2)
    exact ⟨e, B, hB, H⟩

/-! ## The correctly rounded program -/

theorem erfcAnyDirFn_runM (m : Mode) (T : List (BitVec 64)) (g : Fn1D) (cold far name : String) (x : Binary64) :
    (erfcAnyDirFn T g cold far name).runM m x =
      if nfcCond x ∧ zivEq m (ExecFloat.Binary.mul (ncRow m T x).1 (ncRow m T x).2.2 m) (ncRow m T x).1 (ncRow m T x).2.1
      then lbDD m (ExecFloat.Binary.mul (ncRow m T x).1 (ncRow m T x).2.2 m) (ncRow m T x).1 (ncRow m T x).2.1
      else g.runM m x := by
  unfold Fn1D.runM erfcAnyDirFn
  dsimp only
  rw [ncHeadIR_evalM]
  by_cases h : nfcCond x
  · refine (show _ = _ from (ite_eq_left (decide_eq_true h))).trans ?_
    rw [ncRowC_evalM m T h]
    by_cases hz : zivEq m (ExecFloat.Binary.mul (ncRow m T x).1 (ncRow m T x).2.2 m) (ncRow m T x).1 (ncRow m T x).2.1
    · rw [ite_eq_left ⟨h, hz⟩]
      exact ite_eq_left (decide_eq_true hz)
    · rw [ite_eq_right fun c => hz c.2]
      exact ite_eq_right fun c => hz (of_decide_eq_true c)
  · rw [ite_eq_right fun c => h c.1]
    exact ite_eq_right fun c => h (of_decide_eq_true c)

/-- **`mathri_erfc_cr` in the directed modes** (in every mode, in fact). -/
theorem erfcAnyDirFn_isRound {T : List (BitVec 64)} (hT : NfcRowsOK true T) {g : Fn1D} {cold far name : String}
    {m : Mode} {x : Binary64} (hg : IsRound m (erfc (val x)) (g.runM m x)) :
    IsRound m (erfc (val x)) ((erfcAnyDirFn T g cold far name).runM m x) := by
  rw [erfcAnyDirFn_runM]
  split_ifs with h
  · obtain ⟨e, B, -, H⟩ := ncRow_near m hT h.1
    refine zivDDN_round m H ?_ h.2
    have a := FloatLib.Numerics.erf_lt_one (val x)
    have b := FloatLib.Numerics.erf_lt_one (-val x)
    rw [erf_neg] at b
    unfold erfc
    rw [abs_le]; constructor <;> linarith only [a, b]
  · exact hg

/-! ## The faithful program -/

theorem erfcAnyPnFn_runM (m : Mode) (T : List (BitVec 64)) (g : Fn1D) (far name : String) (x : Binary64) :
    (erfcAnyPnFn T g far name).runM m x =
      if nfcCond x then fixDD m (ncRow m T x).1 (ncRow m T x).2.1 else g.runM m x := by
  unfold Fn1D.runM erfcAnyPnFn
  dsimp only
  rw [ncHeadIR_evalM]
  by_cases h : nfcCond x
  · rw [ite_eq_left h]
    refine (show _ = _ from (ite_eq_left (decide_eq_true h))).trans ?_
    rw [ncRowC_evalM m T h]
    rfl
  · rw [ite_eq_right h]
    exact ite_eq_right fun c => h (of_decide_eq_true c)

/-- **`mathri_erfc_pN` with this program in the directed modes**, where it is right with `g` there. -/
theorem erfcAnyPn_spec {T : List (BitVec 64)} (hT : NfcRowsOK true T) {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p)
    (far name : String) {m : Mode} (hm : m.InC)
    (h : ErfcSpec64 (f.runAlt64 g 0x7ff0000000000000#64 m) p) :
    ErfcSpec64 (f.runAlt64 (erfcAnyPnFn T g far name) 0x7ff0000000000000#64 m) p := by
  by_cases hn : m = .nearest
  · have e : ∀ g' : Fn1D, f.runAlt64 g' 0x7ff0000000000000#64 m = f.run := fun g' => by
      funext x; exact ite_eq_right fun c => c.1 hn
    rw [e] at h ⊢; exact h
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := hm.resolve_left hn
  have off : ∀ x : Binary64, ¬ nfcCond x → f.runAlt64 (erfcAnyPnFn T g far name) 0x7ff0000000000000#64 m x =
      f.runAlt64 g 0x7ff0000000000000#64 m x := fun x c => by
    unfold Fn1D.runAlt64; rw [erfcAnyPnFn_runM, ite_eq_right c]
  have inR : ∀ x : Binary64, nfcCond x → Fin64 (f.runAlt64 (erfcAnyPnFn T g far name) 0x7ff0000000000000#64 m x) ∧
      |val (f.runAlt64 (erfcAnyPnFn T g far name) 0x7ff0000000000000#64 m x) - erfc (val x)| ≤
        2 ^ p * ulp (erfc (val x)) := fun x c => by
    obtain ⟨hx, -⟩ := cond_range c
    have ha : alt64Cond 0x7ff0000000000000#64 x := by
      unfold alt64Cond; rw [word64_abs_toNat]; exact sp64_fin_lt hx
    have e : f.runAlt64 (erfcAnyPnFn T g far name) 0x7ff0000000000000#64 m x =
        fixDD m (ncRow m T x).1 (ncRow m T x).2.1 :=
      (ite_eq_left (show m ≠ .nearest ∧ _ from ⟨hn, ha⟩)).trans
        ((erfcAnyPnFn_runM m T g far name x).trans (ite_eq_left c))
    rw [e]
    obtain ⟨_, B, hB, H⟩ := ncRow_near m hT c
    obtain ⟨fy, hy⟩ := H.faithful hB hd
    refine ⟨fy, hy.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
    exact le_trans (by positivity) (ulp64_ge_min _)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have out : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → ¬ nfcCond x := fun x c k =>
    c ⟨(cond_range k).1, (cond_range k).2.1⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases c : nfcCond x
    · exact inR x c
    · rw [off x c]; exact h1 x hx
  · rw [off x (out x fun k => nan_not_fin hx k.1)]; exact h2 x hx
  · rw [off _ (out _ fun k => absurd k.1 (by decide +kernel))]; exact h3
  · rw [off _ (out _ fun k => absurd k.1 (by decide +kernel))]; exact h4
  · rw [off x (out x fun k => k.2 h0)]; exact h5 x hx h0

end Mathri.Erfc
