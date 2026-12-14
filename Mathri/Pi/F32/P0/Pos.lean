/-
The positive path of the binary32 `sinpi`, `cospi` and `tanpi` with the kernel `K` (`Mathri.Pi.pfPosGM`)
at `0 ≤ a < 2^24`: faithful off the zeros and poles when `K` has the rounding error `PfKerOK`
(`pfPosGM_acc`), and the word of `pfExact` at the multiples of `1/2` (`pfPosGM_grid`), where the
reduction is exact and the value is the kernel at `t = ±0`, checked by evaluation in every mode
(`pfZeroOKG`).
-/
module

import Mathri.Pi.F32.P0.Val
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Pi.F32.P0.KerSpec
import Mathri.Pi.F32.AnyMode.Red
public import Mathri.Pi.F32.Spec

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The positive path at `t = ±0` on the table entries of `pfExact`, with the kernel `K` in the
mode `m`, by evaluation. -/
def pfZeroOKG1 (m : Mode) (K : Ker7) (W : CRWords) : Bool :=
  [0, 2 ^ 63].all fun z => pfExact.all fun e =>
    ExecFloat.Binary.toNatBits
      (pfRndBF m e.1 (pfValGM m K W e.1 (ExecFloat.Binary.ofNatBits z) (BitVec.ofNat 32 e.2.1))) ==
      e.2.2

/-- `pfZeroOKG1` for the kernel `k` in every mode. -/
def pfZeroOKG (k : KerImpl) (W : CRWords) : Prop := ∀ m : Mode, pfZeroOKG1 m (k.F m) W = true

/-- The value depends on the index modulo 256 only. -/
private theorem pfValGM_idx (m : Mode) {K : Ker7} {W : CRWords} (hSN : W.SN.length = 256) (hCS : W.CS.length = 256)
    (fn : PiFn) (t : Binary64) (i : BitVec 32) :
    pfValGM m K W fn t i = pfValGM m K W fn t (BitVec.ofNat 32 (i.toNat % 256)) := by
  have h1 : (BitVec.ofNat 32 (i.toNat % 256)).toNat = i.toNat % 256 := by
    rw [BitVec.toNat_ofNat]; have := i.isLt; omega
  have h2 : (BitVec.ofNat 32 (i.toNat % 256) + 64#32).toNat % 256 = (i + 64#32).toNat % 256 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, h1]; have := i.isLt
    simp only [show (64#32).toNat = 64 from rfl]; omega
  cases fn <;> simp only [pfValGM, kerAt, hSN, hCS, h1, h2, Nat.mod_mod]

/-- A finite binary64 is not an infinity word. -/
private theorem not_inf_word {q : Binary64} (hq : Fin64 q) :
    ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q) &&& 0x7fffffffffffffff#64) =
      0x7ff0000000000000#64 := by
  intro h
  have hw := (fin_iff_word64 q).1 hq
  have hlt := toNatBits_lt64 q
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this
  omega

private theorem pfRndBF_fin (m : Mode) (fn : PiFn) {q : Binary64} (hq : Fin64 q) :
    pfRndBF m fn q = F32.rndBF m q := by
  cases fn
  · rfl
  · rfl
  · show pfRndInfB m q = _
    unfold pfRndInfB; rw [ite_eq_right (not_inf_word hq)]

/-- **The positive path off the zeros and poles** is faithful. -/
theorem pfPosGM_acc (m : Mode) {K7 : Ker7} (hKR : PfKerOK K7) {P : CRTab} {W : CRWords} (hI : CRInst P W) (fn : PiFn)
    {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h24 : F32.val a < 2 ^ 24)
    (hns : ¬ pifSpecial fn (F32.val a)) :
    Acc32 (some 0) (pfPosGM m K7 W fn a) (pifR fn (F32.val a)) := by
  obtain ⟨hf, hb, h26⟩ := pfValGM_spec m hKR hI fn ha h0 h24 hns
  unfold pfPosGM
  rw [pfRndBF_fin m fn hf]
  have hmax : |val (pfValGM m K7 W fn (pfRedM m a).1 (pfIdx (pfRedM m a).2))| ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]; refine h26.trans ?_; norm_num
  obtain ⟨hf', hw⟩ := F32.rndBF_spec m hf hmax
  refine ⟨hf', ?_⟩
  show _ ≤ (2 : ℝ) ^ (0 : ℤ) * _
  rw [zpow_zero, one_mul]
  exact F32.faithful_of_le hw hb

/-- **The positive path at `a = L/128`** with `L ≡ 0 mod 64` gives the word of `pfExact`. -/
theorem pfPosGM_grid (m : Mode) {k : KerImpl} {W : CRWords} (hSN : W.SN.length = 256)
    (hCS : W.CS.length = 256) (hZ : pfZeroOKG k W) {fn : PiFn} {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) {L : ℤ} (hL : 128 * F32.val a = L) {w : Nat}
    (hmem : (fn, (L % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits (pfPosGM m (k.F m) W fn a) = w := by
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRedM_spec m ha h0 h24
  have hK := red_exact hL hT
  subst hK
  unfold pfPosGM
  rw [pfValGM_idx m hSN hCS, hidx]
  have key : ∀ z ∈ [0, 2 ^ 63], ExecFloat.Binary.toNatBits
      (pfRndBF m fn (pfValGM m (k.F m) W fn (ExecFloat.Binary.ofNatBits z)
        (BitVec.ofNat 32 (K % 256).toNat))) = w := by
    intro z hz
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 (hZ m) z hz) (fn, (K % 256).toNat, w) hmem
    exact beq_iff_eq.1 h2
  rcases eq_zero_word hft (by rw [htv, hL]; ring) with e | e <;> rw [e]
  · exact key 0 (by simp)
  · exact key (2 ^ 63) (by simp)

end Mathri.Pi
