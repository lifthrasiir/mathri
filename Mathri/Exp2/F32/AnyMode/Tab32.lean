/-
Binary32 kernels for the low accuracies of the binary32 exponentials, in any rounding mode: a table of
`2^(j/256)` in binary32, read with the exponent added in place as `Mathri.FastM.teF` reads the binary64 one,

    s  = 1.5·2^15 + k/256                         (`Mathri.FastM.big_round`: k/256 within 1/256 of log2 of the result)
    te = float(T[bits(s) mod 256] + (bits(s) << 15))         2^(k/256)·(1 + h²/4),  h = log 2/256
    y  = te                                       within 2^-8 of 2^(k/256 + r) for |r| ≤ 1/256 (`te32_close`)
    y  = te + te·R,  R ≈ r·log 2                  within 2^-18 (`lin32_close`)

The factor `1 + h²/4` halves the error of `1 + R` for `e^R`: it leaves `h²/4` of each sign. A mode other than
round-to-nearest moves `s` by up to a whole step, not half of one, which both bounds allow.
-/
module

public import Mathri.Exp2.F32.CR.RedM
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `2^(j/256)·(1 + h²/4)` in binary32, less `j·2^15`. -/
def T32 : List (BitVec 32) := [
    0x3f80000f#32, 0x3f7fd8e7#32, 0x3f7fb1fd#32, 0x3f7f8b50#32, 0x3f7f64e1#32, 0x3f7f3eb1#32,
    0x3f7f18bf#32, 0x3f7ef30b#32, 0x3f7ecd96#32, 0x3f7ea860#32, 0x3f7e8369#32, 0x3f7e5eb1#32,
    0x3f7e3a39#32, 0x3f7e1600#32, 0x3f7df206#32, 0x3f7dce4d#32, 0x3f7daad3#32, 0x3f7d879a#32,
    0x3f7d64a2#32, 0x3f7d41e9#32, 0x3f7d1f72#32, 0x3f7cfd3b#32, 0x3f7cdb46#32, 0x3f7cb992#32,
    0x3f7c981f#32, 0x3f7c76ee#32, 0x3f7c55ff#32, 0x3f7c3551#32, 0x3f7c14e6#32, 0x3f7bf4bd#32,
    0x3f7bd4d7#32, 0x3f7bb533#32, 0x3f7b95d3#32, 0x3f7b76b5#32, 0x3f7b57db#32, 0x3f7b3944#32,
    0x3f7b1af0#32, 0x3f7afce1#32, 0x3f7adf15#32, 0x3f7ac18e#32, 0x3f7aa44b#32, 0x3f7a874c#32,
    0x3f7a6a92#32, 0x3f7a4e1d#32, 0x3f7a31ee#32, 0x3f7a1603#32, 0x3f79fa5e#32, 0x3f79deff#32,
    0x3f79c3e5#32, 0x3f79a911#32, 0x3f798e84#32, 0x3f79743d#32, 0x3f795a3d#32, 0x3f794083#32,
    0x3f792711#32, 0x3f790de6#32, 0x3f78f502#32, 0x3f78dc65#32, 0x3f78c411#32, 0x3f78ac04#32,
    0x3f78943f#32, 0x3f787cc3#32, 0x3f78658f#32, 0x3f784ea5#32, 0x3f783803#32, 0x3f7821aa#32,
    0x3f780b9a#32, 0x3f77f5d4#32, 0x3f77e058#32, 0x3f77cb26#32, 0x3f77b63e#32, 0x3f77a1a0#32,
    0x3f778d4c#32, 0x3f777944#32, 0x3f776586#32, 0x3f775214#32, 0x3f773eed#32, 0x3f772c11#32,
    0x3f771981#32, 0x3f77073d#32, 0x3f76f545#32, 0x3f76e39a#32, 0x3f76d23b#32, 0x3f76c129#32,
    0x3f76b064#32, 0x3f769fed#32, 0x3f768fc2#32, 0x3f767fe5#32, 0x3f767057#32, 0x3f766116#32,
    0x3f765223#32, 0x3f76437f#32, 0x3f763529#32, 0x3f762723#32, 0x3f76196b#32, 0x3f760c03#32,
    0x3f75feeb#32, 0x3f75f222#32, 0x3f75e5a9#32, 0x3f75d980#32, 0x3f75cda8#32, 0x3f75c220#32,
    0x3f75b6e9#32, 0x3f75ac04#32, 0x3f75a16f#32, 0x3f75972c#32, 0x3f758d3b#32, 0x3f75839b#32,
    0x3f757a4e#32, 0x3f757154#32, 0x3f7568ab#32, 0x3f756056#32, 0x3f755854#32, 0x3f7550a5#32,
    0x3f754949#32, 0x3f754242#32, 0x3f753b8e#32, 0x3f75352e#32, 0x3f752f23#32, 0x3f75296c#32,
    0x3f75240b#32, 0x3f751efe#32, 0x3f751a47#32, 0x3f7515e5#32, 0x3f7511da#32, 0x3f750e24#32,
    0x3f750ac4#32, 0x3f7507bb#32, 0x3f750509#32, 0x3f7502ae#32, 0x3f7500aa#32, 0x3f74fefd#32,
    0x3f74fda8#32, 0x3f74fcab#32, 0x3f74fc06#32, 0x3f74fbb9#32, 0x3f74fbc5#32, 0x3f74fc2a#32,
    0x3f74fce9#32, 0x3f74fe00#32, 0x3f74ff71#32, 0x3f75013c#32, 0x3f750361#32, 0x3f7505e0#32,
    0x3f7508ba#32, 0x3f750bef#32, 0x3f750f7f#32, 0x3f75136a#32, 0x3f7517b1#32, 0x3f751c53#32,
    0x3f752152#32, 0x3f7526ad#32, 0x3f752c64#32, 0x3f753278#32, 0x3f7538ea#32, 0x3f753fb8#32,
    0x3f7546e4#32, 0x3f754e6e#32, 0x3f755656#32, 0x3f755e9d#32, 0x3f756742#32, 0x3f757046#32,
    0x3f7579a9#32, 0x3f75836b#32, 0x3f758d8d#32, 0x3f75980f#32, 0x3f75a2f0#32, 0x3f75ae33#32,
    0x3f75b9d6#32, 0x3f75c5da#32, 0x3f75d23f#32, 0x3f75df05#32, 0x3f75ec2d#32, 0x3f75f9b8#32,
    0x3f7607a4#32, 0x3f7615f3#32, 0x3f7624a5#32, 0x3f7633ba#32, 0x3f764332#32, 0x3f76530d#32,
    0x3f76634d#32, 0x3f7673f1#32, 0x3f7684f9#32, 0x3f769665#32, 0x3f76a837#32, 0x3f76ba6e#32,
    0x3f76cd0a#32, 0x3f76e00c#32, 0x3f76f374#32, 0x3f770743#32, 0x3f771b78#32, 0x3f773014#32,
    0x3f774517#32, 0x3f775a81#32, 0x3f777053#32, 0x3f77868d#32, 0x3f779d30#32, 0x3f77b43b#32,
    0x3f77cbaf#32, 0x3f77e38c#32, 0x3f77fbd2#32, 0x3f781482#32, 0x3f782d9c#32, 0x3f784720#32,
    0x3f78610f#32, 0x3f787b69#32, 0x3f78962e#32, 0x3f78b15e#32, 0x3f78ccfa#32, 0x3f78e902#32,
    0x3f790576#32, 0x3f792257#32, 0x3f793fa5#32, 0x3f795d60#32, 0x3f797b88#32, 0x3f799a1e#32,
    0x3f79b922#32, 0x3f79d895#32, 0x3f79f876#32, 0x3f7a18c7#32, 0x3f7a3986#32, 0x3f7a5ab5#32,
    0x3f7a7c54#32, 0x3f7a9e63#32, 0x3f7ac0e3#32, 0x3f7ae3d4#32, 0x3f7b0735#32, 0x3f7b2b08#32,
    0x3f7b4f4d#32, 0x3f7b7403#32, 0x3f7b992c#32, 0x3f7bbec8#32, 0x3f7be4d6#32, 0x3f7c0b58#32,
    0x3f7c324e#32, 0x3f7c59b7#32, 0x3f7c8194#32, 0x3f7ca9e6#32, 0x3f7cd2ad#32, 0x3f7cfbe9#32,
    0x3f7d259b#32, 0x3f7d4fc2#32, 0x3f7d7a5f#32, 0x3f7da573#32, 0x3f7dd0fd#32, 0x3f7dfcff#32,
    0x3f7e2978#32, 0x3f7e5668#32, 0x3f7e83d1#32, 0x3f7eb1b2#32, 0x3f7ee00c#32, 0x3f7f0ede#32,
    0x3f7f3e2a#32, 0x3f7f6df0#32, 0x3f7f9e30#32, 0x3f7fceea#32]

/-- `T[bits(s) mod 256] + (bits(s) << 15)`, as a binary32. -/
noncomputable def te32F (s : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    (T32.getD ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)).toNat % T32.length) 0 +
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s) <<< 15).toNat

/-- The MathriIR of `te32F`. -/
def te32IR {Γ : List Ty} (s : Exp Γ .f32) : Exp Γ .f32 :=
  .ofBits (.iadd (.table "" T32 (.bits s)) (.shl (.bits s) 15))

theorem te32IR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (s : Exp Γ .f32) (ρ : Env Γ) :
    (te32IR s).evalM m pool ρ = te32F (s.evalM m pool ρ) := (rfl)

/-- The significand of the entry `j`. -/
def sig32 (j : ℕ) : ℕ := (T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat - 1065353216 + 2 ^ 23

/-- The check of the table: each entry is a word of `[1, 2)`, and with `q = 1 - 1833/10^9` its value times `q`
is within `7·10^-8` of `2^(j/256)`, relatively. -/
def tab32OK : Bool :=
  T32.length == 256 && (List.range 256).all fun j =>
    decide ((T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat / 2 ^ 23 = 127) &&
    decide (((sig32 j : ℚ) * 999998167 * 99999993) ^ 256 ≤ 2 ^ j * ((2 : ℚ) ^ 23 * 10 ^ 9 * 10 ^ 8) ^ 256) &&
    decide (2 ^ j * ((2 : ℚ) ^ 23 * 10 ^ 9 * 10 ^ 8) ^ 256 ≤ ((sig32 j : ℚ) * 999998167 * 100000007) ^ 256)

set_option maxRecDepth 100000 in
theorem tab32_ok : tab32OK = true := by decide +kernel

private theorem length32 : T32.length = 256 := by
  have h := tab32_ok
  unfold tab32OK at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem sig32_eq (j : ℕ) :
    sig32 j = (T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat - 1065353216 + 2 ^ 23 := rfl

seal T32 sig32

private theorem entry {j : ℕ} (hj : j < 256) :
    (T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat / 2 ^ 23 = 127 ∧
      |(sig32 j : ℝ) / 2 ^ 23 * (999998167 / 10 ^ 9) - (2 : ℝ) ^ ((j : ℝ) / (2 ^ 8 : ℕ))| ≤
        7 / 10 ^ 8 * ((sig32 j : ℝ) / 2 ^ 23 * (999998167 / 10 ^ 9)) := by
  have h := tab32_ok
  unfold tab32OK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h.2 j hj
  refine ⟨h0, ?_⟩
  set S : ℝ := (sig32 j : ℝ) with hS
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have h1' : (S * 999998167 * 99999993) ^ 256 ≤ 2 ^ j * ((2 : ℝ) ^ 23 * 10 ^ 9 * 10 ^ 8) ^ 256 := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  have h2' : 2 ^ j * ((2 : ℝ) ^ 23 * 10 ^ 9 * 10 ^ 8) ^ 256 ≤ (S * 999998167 * 100000007) ^ 256 := by
    have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
  have hD : (0 : ℝ) < ((2 : ℝ) ^ 23 * 10 ^ 9 * 10 ^ 8) ^ 256 := by positivity
  obtain ⟨a, b⟩ := Mathri.Real.two_rpow_div_mem (N := 2 ^ 8) (j := j)
    (lo := S * 999998167 * 99999993 / (2 ^ 23 * 10 ^ 9 * 10 ^ 8))
    (hi := S * 999998167 * 100000007 / (2 ^ 23 * 10 ^ 9 * 10 ^ 8)) (by positivity) (by positivity)
    (by rw [show (2 ^ 8 : ℕ) = 256 from rfl, div_pow, div_le_iff₀ hD]; exact h1')
    (by rw [show (2 ^ 8 : ℕ) = 256 from rfl, div_pow, le_div_iff₀ hD]; exact h2')
  rw [abs_le]
  constructor <;> linarith only [a, b]

private theorem word32 {t w s : BitVec 32} {k : ℤ} (hs : (s.toNat : ℤ) = wBig 8 + k)
    (hw : w = t + BitVec.ofNat 32 ((k % 256).toNat * 2 ^ 15)) (hw1 : w.toNat / 2 ^ 23 = 127)
    (h1 : -126 ≤ k / 256) (h2 : k / 256 ≤ 127) :
    (t + s <<< 15).toNat = (127 + k / 256).toNat * 2 ^ 23 + w.toNat % 2 ^ 23 := by
  have htl := t.isLt
  have e1 : (s <<< 15).toNat = s.toNat * 2 ^ 15 % 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have e2 : w.toNat = (t.toNat + (k % 256).toNat * 2 ^ 15 % 2 ^ 32) % 2 ^ 32 := by
    rw [hw, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.toNat_add, e1]
  unfold wBig at hs
  norm_num at hs e2 h1 h2 hw1 ⊢
  omega

private theorem split256 (k : ℤ) : (2 : ℝ) ^ ((k : ℝ) / 256) =
    (2 : ℝ) ^ (((k % 256).toNat : ℝ) / (2 ^ 8 : ℕ)) * (2 : ℝ) ^ (k / 256) := by
  have h := two_rpow_split 8 k
  norm_num at h ⊢
  exact h

/-- The word put together, as a number. -/
private theorem te32_val {W j : ℕ} {e : ℤ} (hsig : sig32 j = 2 ^ 23 + W % 2 ^ 23) (h1 : -126 ≤ e) (h2 : e ≤ 126) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits ((127 + e).toNat * 2 ^ 23 + W % 2 ^ 23) : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits ((127 + e).toNat * 2 ^ 23 + W % 2 ^ 23) : Binary32) =
        (sig32 j : ℝ) / 2 ^ 23 * (2 : ℝ) ^ e := by
  have hF : W % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have a2 := F32.val32_ofNatBits_normal false (127 + e).toNat (W % 2 ^ 23) (by omega) (by omega) hF
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at a2
  refine ⟨a2.1, ?_⟩
  rw [a2.2, hsig, show (((127 + e).toNat : ℤ) - 150) = e + (-23 : ℤ) by omega,
    zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]
  ring

/-- **The table entry**: `te·q`, `q = 1 - 1833/10^9`, is within `7·10^-8` of `2^(k/256)`, relatively. -/
theorem te32_spec {s : Binary32} {k : ℤ} (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 8 + k)
    (h1 : -32200 ≤ k) (h2 : k ≤ 32200) :
    F32.Fin32 (te32F s) ∧ 1 / 2 ^ 126 ≤ F32.val (te32F s) ∧ F32.val (te32F s) ≤ 2 ^ 126 ∧
      |F32.val (te32F s) * (999998167 / 10 ^ 9) - (2 : ℝ) ^ ((k : ℝ) / 256)| ≤
        7 / 10 ^ 8 * (F32.val (te32F s) * (999998167 / 10 ^ 9)) := by
  have hslt : ExecFloat.Binary.toNatBits s < 2 ^ 32 :=
    (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  have hsn : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)).toNat = ExecFloat.Binary.toNatBits s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt]
  have hl := length32
  have hjl : (k % 256).toNat < 256 := by omega
  have hj : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)).toNat % T32.length = (k % 256).toNat := by
    rw [hsn, hl]; unfold wBig at hs; norm_num at hs ⊢; omega
  obtain ⟨hw1, hent⟩ := entry hjl
  set j := (k % 256).toNat with hjd
  have hW := word32 (t := T32.getD j 0) (w := T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15))
    (s := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)) (k := k) (by rw [hsn]; exact hs) rfl hw1
    (by omega) (by omega)
  have hsig : sig32 j = (T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat - 1065353216 + 2 ^ 23 :=
    sig32_eq j
  set W := (T32.getD j 0 + BitVec.ofNat 32 (j * 2 ^ 15)).toNat with hWd
  set e := k / 256 with hed
  have hsig' : sig32 j = 2 ^ 23 + W % 2 ^ 23 := by rw [hsig]; omega
  have hF : W % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have ht : te32F s = ExecFloat.Binary.ofNatBits ((127 + e).toNat * 2 ^ 23 + W % 2 ^ 23) := by
    unfold te32F; rw [hj, hW]
  obtain ⟨tf, hv⟩ := te32_val hsig' (show -126 ≤ e by omega) (by omega)
  rw [← ht] at tf hv
  have hZ : (0 : ℝ) < 2 ^ e := by positivity
  have s1 : (1 : ℝ) ≤ (sig32 j : ℝ) / 2 ^ 23 := by
    rw [hsig', le_div_iff₀ (by positivity)]; push_cast
    have : (0 : ℝ) ≤ ((W % 2 ^ 23 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at this; linarith only [this]
  have s2 : (sig32 j : ℝ) / 2 ^ 23 ≤ 2 := by
    rw [hsig', div_le_iff₀ (by positivity)]; push_cast
    have : ((W % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF.le
    push_cast at this; linarith only [this]
  have z1 : 1 / 2 ^ 126 ≤ (2 : ℝ) ^ e := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (-126 : ℤ) ≤ e by omega)
    rwa [show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num] at this
  have z2 : (2 : ℝ) ^ e ≤ 2 ^ 125 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show e ≤ 125 by omega)
    rwa [show (2 : ℝ) ^ (125 : ℤ) = 2 ^ 125 by norm_num] at this
  have hsplit := split256 k
  refine ⟨tf, ?_, ?_, ?_⟩
  · rw [hv]
    calc (1 : ℝ) / 2 ^ 126 ≤ 2 ^ e := z1
      _ ≤ _ := le_mul_of_one_le_left hZ.le s1
  · rw [hv]
    calc _ ≤ 2 * (2 : ℝ) ^ 125 := mul_le_mul s2 z2 hZ.le (by norm_num)
      _ = 2 ^ 126 := by norm_num
  · rw [hv, hsplit]
    have e1 : (sig32 j : ℝ) / 2 ^ 23 * (2 : ℝ) ^ e * (999998167 / 10 ^ 9) -
        (2 : ℝ) ^ ((j : ℝ) / (2 ^ 8 : ℕ)) * (2 : ℝ) ^ e =
        ((sig32 j : ℝ) / 2 ^ 23 * (999998167 / 10 ^ 9) - (2 : ℝ) ^ ((j : ℝ) / (2 ^ 8 : ℕ))) * 2 ^ e := by ring
    rw [e1, abs_mul, abs_of_pos hZ]
    have := mul_le_mul_of_nonneg_right hent hZ.le
    linarith only [this]

/-! ## The bounds on the reals -/

private theorem exp_near {R : ℝ} (hR : |R| ≤ 272 / 10 ^ 5) :
    |Real.exp R - (1 + R + R ^ 2 / 2)| ≤ 5 / 10 ^ 9 := by
  have hT := Real.exp_bound (x := R) (hR.trans (by norm_num)) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hT
  norm_num at hT
  have h3 : |R| ^ 3 ≤ (272 / 10 ^ 5) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hR 3
  norm_num at h3 ⊢
  linarith only [hT, h3]

/-- **The table alone**: within `2^-8` of `G·e^R`. -/
theorem te32_close {te G R : ℝ} (hG : 0 < G)
    (h : |te * (999998167 / 10 ^ 9) - G| ≤ 7 / 10 ^ 8 * (te * (999998167 / 10 ^ 9)))
    (hR : |R| ≤ 272 / 10 ^ 5) : |te - G * Real.exp R| ≤ 1 / 2 ^ 8 * (G * Real.exp R) := by
  obtain ⟨e1, e2⟩ := abs_le.1 (exp_near hR)
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hs : R ^ 2 ≤ (272 / 10 ^ 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have hs0 := sq_nonneg R
  obtain ⟨t1, t2⟩ := abs_le.1 h
  have E1 : 997279 / 10 ^ 6 ≤ Real.exp R := by norm_num at e1 r1 ⊢; linarith only [e1, r1, hs0]
  have E2 : Real.exp R ≤ 1002724 / 10 ^ 6 := by norm_num at e2 r2 hs ⊢; linarith only [e2, r2, hs]
  have g1 := mul_le_mul_of_nonneg_left E1 hG.le
  have g2 := mul_le_mul_of_nonneg_left E2 hG.le
  rw [abs_le]
  constructor <;> (norm_num at t1 t2 g1 g2 ⊢; linarith only [t1, t2, g1, g2, hG])

/-- **The table and `1 + R`**: `y` within `E` of `te·(1 + R)` is within `E + 2·10^-6` of `G·e^R`, up to a
factor `1.004`. -/
theorem lin32_close {te G R y E : ℝ} (ht : 0 < te) (hG : 0 < G)
    (h : |te * (999998167 / 10 ^ 9) - G| ≤ 7 / 10 ^ 8 * (te * (999998167 / 10 ^ 9)))
    (hR : |R| ≤ 272 / 10 ^ 5) (hE0 : 0 ≤ E) (hy : |y - te * (1 + R)| ≤ E * te) :
    |y - G * Real.exp R| ≤ (E + 2 / 10 ^ 6) * (1004 / 1000) * (G * Real.exp R) := by
  have e0 := exp_near hR
  obtain ⟨e1, -⟩ := abs_le.1 e0
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hs : R ^ 2 ≤ (272 / 10 ^ 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have hs0 := sq_nonneg R
  have E1 : 997279 / 10 ^ 6 ≤ Real.exp R := by norm_num at e1 r1 ⊢; linarith only [e1, r1, hs0]
  have E2 : Real.exp R ≤ 1002724 / 10 ^ 6 := by
    have := (abs_le.1 e0).2; norm_num at this r2 hs ⊢; linarith only [this, r2, hs]
  have hX : 0 < Real.exp R := Real.exp_pos R
  -- `te ≤ 1.004·G·e^R`
  obtain ⟨t1, t2⟩ := abs_le.1 h
  have hte : te ≤ 1004 / 1000 * (G * Real.exp R) := by
    have g1 := mul_le_mul_of_nonneg_left E1 hG.le
    norm_num at t2 g1 ⊢; linarith only [t2, g1, hG, ht]
  -- `(1 + R) - q·e^R`
  have hp : |(1 + R) - 999998167 / 10 ^ 9 * Real.exp R| ≤ 1877 / 10 ^ 9 := by
    obtain ⟨x1, x2⟩ := abs_le.1 e0
    rw [abs_le]
    constructor <;> (norm_num at x1 x2 hs r1 r2 ⊢; linarith only [x1, x2, hs, hs0, r1, r2])
  have e : y - G * Real.exp R = (y - te * (1 + R)) + te * ((1 + R) - 999998167 / 10 ^ 9 * Real.exp R) +
      (te * (999998167 / 10 ^ 9) - G) * Real.exp R := by ring
  have a1 : |te * ((1 + R) - 999998167 / 10 ^ 9 * Real.exp R)| ≤ te * (1877 / 10 ^ 9) := by
    rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hp ht.le
  have a2 : |(te * (999998167 / 10 ^ 9) - G) * Real.exp R| ≤ te * (71 / 10 ^ 9) := by
    rw [abs_mul, abs_of_pos hX]
    have := mul_le_mul h E2 hX.le (by positivity)
    refine this.trans ?_
    norm_num; linarith only [ht]
  have a3 : |y - G * Real.exp R| ≤ (E + 2 / 10 ^ 6) * te := by
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    norm_num at a1 a2 ⊢
    linarith only [hy, a1, a2, ht]
  refine a3.trans ?_
  have := mul_le_mul_of_nonneg_left hte (show 0 ≤ E + 2 / 10 ^ 6 by positivity)
  linarith only [this]

/-! ## One binary32 operation in a mode -/

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in

theorem round32_err (m : Mode) (z : ℝ) :
    |Model.roundAt F32.fmt z m - z| ≤ 1 / 2 ^ 23 * |z| + 1 / 2 ^ 149 := by
  obtain ⟨δ, e, hr, hδ, he, -⟩ := Model.round_standardModel F32.fmt (roundingFunction m) z
  rw [← Model.roundAt_eq_round] at hr
  rw [Model.unitRoundoffAt_eq, F32.fmt_frac] at hδ
  rw [Model.underflowErrorAt_eq, F32.fmt_minSub] at he
  rw [hr, show z * (1 + δ) + e - z = z * δ + e by ring]
  have h1 : |δ| ≤ 1 / 2 ^ 23 := hδ.trans (by norm_num)
  have h2 : |e| ≤ 1 / 2 ^ 149 := he.trans (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

theorem mulM32_spec (m : Mode) {a b : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b)
    (hr : |F32.val a * F32.val b| ≤ 2 ^ (127 : ℤ)) :
    F32.Fin32 (ExecFloat.Binary.mul a b m) ∧ F32.val (ExecFloat.Binary.mul a b m) =
      Model.roundAt F32.fmt (F32.val a * F32.val b) m := by
  unfold F32.Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.mul_finite_roundAt F32.fmt_ieee ha hb (hr.trans F32.big_le_posMax)

/-- The absolute error of an operation, against `te`. -/
private theorem tiny_le {te : ℝ} (h : 1 / 2 ^ 126 ≤ te) : 1 / 2 ^ 149 ≤ 1 / 2 ^ 23 * te := by
  have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 23)
  refine le_trans ?_ this
  norm_num

/-- `fma(te, r, te)`, `r` within `e1` of `R`: within `e1 + 2.5·10^-7` of `te·(1 + R)`. -/
theorem linFma_spec (m : Mode) {te r : Binary32} (ht : F32.Fin32 te) (h1 : 1 / 2 ^ 126 ≤ F32.val te)
    (h2 : F32.val te ≤ 2 ^ 126) (hr : F32.Fin32 r) {R e1 : ℝ} (he : e1 ≤ 1 / 10 ^ 5)
    (hR : |R| ≤ 272 / 10 ^ 5) (hrR : |F32.val r - R| ≤ e1) :
    F32.Fin32 (ExecFloat.Binary.fma te r te m) ∧
      |F32.val (ExecFloat.Binary.fma te r te m) - F32.val te * (1 + R)| ≤
        (e1 + 25 / 10 ^ 8) * F32.val te := by
  have h0 : 0 < F32.val te := lt_of_lt_of_le (by positivity) h1
  set t := F32.val te
  have hr1 : |F32.val r| ≤ 274 / 10 ^ 5 := by
    have h3 := abs_add_le (F32.val r - R) R
    rw [sub_add_cancel] at h3
    norm_num [-abs_mul] at he hR ⊢; linarith only [h3, he, hR, hrR]
  have hb : |t * F32.val r + t| ≤ 1003 / 1000 * t := by
    rw [show t * F32.val r + t = t * (F32.val r + 1) by ring, abs_mul, abs_of_pos h0, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ h0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; norm_num [-abs_mul] at hr1 ⊢; linarith only [hr1]
  obtain ⟨yf, yv⟩ := fmaM32_spec m ht hr ht (by
    refine hb.trans ?_
    have : (1003 : ℝ) / 1000 * 2 ^ 126 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [h2, this])
  refine ⟨yf, ?_⟩
  have hy := round32_err m (t * F32.val r + t)
  rw [← yv] at hy
  have hT := tiny_le h1
  have hd : |t * (F32.val r - R)| ≤ t * e1 := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left hrR h0.le
  have e : F32.val (ExecFloat.Binary.fma te r te m) - t * (1 + R) =
      (F32.val (ExecFloat.Binary.fma te r te m) - (t * F32.val r + t)) + t * (F32.val r - R) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  norm_num [-abs_mul] at hy hb hT ⊢
  linarith only [hy, hb, hT, hd, h0]

/-- `fma(te·r, c, te)`, `r·c` within `e1` of `R`: within `e1 + 8·10^-7` of `te·(1 + R)`. -/
theorem linMul_spec (m : Mode) {te r c : Binary32} (ht : F32.Fin32 te) (h1 : 1 / 2 ^ 126 ≤ F32.val te)
    (h2 : F32.val te ≤ 2 ^ 126) (hr : F32.Fin32 r) (hc : F32.Fin32 c) {R e1 : ℝ} (he : e1 ≤ 1 / 10 ^ 5)
    (hR : |R| ≤ 272 / 10 ^ 5) (hrs : |F32.val r| ≤ 1 / 200) (hcs : |F32.val c| ≤ 3)
    (hrR : |F32.val r * F32.val c - R| ≤ e1) :
    F32.Fin32 (ExecFloat.Binary.fma (ExecFloat.Binary.mul te r m) c te m) ∧
      |F32.val (ExecFloat.Binary.fma (ExecFloat.Binary.mul te r m) c te m) - F32.val te * (1 + R)| ≤
        (e1 + 8 / 10 ^ 7) * F32.val te := by
  have h0 : 0 < F32.val te := lt_of_lt_of_le (by positivity) h1
  set t := F32.val te
  have hT := tiny_le h1
  have hp1 : |t * F32.val r| ≤ t * (1 / 200) := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left hrs h0.le
  obtain ⟨pf, pv⟩ := mulM32_spec m ht hr (by
    refine hp1.trans ?_
    have : (2 : ℝ) ^ 126 * (1 / 200) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [h2, this])
  have hp := round32_err m (t * F32.val r)
  rw [← pv] at hp
  set p := ExecFloat.Binary.mul te r m
  have hp' : |F32.val p - t * F32.val r| ≤ 12 / 10 ^ 8 * t := by
    norm_num [-abs_mul] at hp hp1 hT ⊢; linarith only [hp, hp1, hT, h0]
  have hpc : |(F32.val p - t * F32.val r) * F32.val c| ≤ 36 / 10 ^ 8 * t := by
    rw [abs_mul]
    have := mul_le_mul hp' hcs (abs_nonneg _) (by positivity)
    refine this.trans (le_of_eq (by ring))
  have hd : |t * (F32.val r * F32.val c - R)| ≤ t * e1 := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left hrR h0.le
  have hz : |(F32.val p * F32.val c + t) - t * (1 + R)| ≤ (e1 + 36 / 10 ^ 8) * t := by
    have e : (F32.val p * F32.val c + t) - t * (1 + R) =
        (F32.val p - t * F32.val r) * F32.val c + t * (F32.val r * F32.val c - R) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hpc, hd]
  have hb : |F32.val p * F32.val c + t| ≤ 1003 / 1000 * t := by
    have h3 := abs_add_le ((F32.val p * F32.val c + t) - t * (1 + R)) (t * (1 + R))
    rw [sub_add_cancel] at h3
    have h4 : |t * (1 + R)| ≤ t * (100272 / 10 ^ 5) := by
      rw [abs_mul, abs_of_pos h0]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; norm_num [-abs_mul] at hR ⊢; linarith only [hR]
    have h5 := mul_le_mul_of_nonneg_right he h0.le
    norm_num [-abs_mul] at hz h4 h5 ⊢
    linarith only [h3, hz, h4, h5, h0]
  obtain ⟨yf, yv⟩ := fmaM32_spec m pf hc ht (by
    refine hb.trans ?_
    have : (1003 : ℝ) / 1000 * 2 ^ 126 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [h2, this])
  refine ⟨yf, ?_⟩
  have hy := round32_err m (F32.val p * F32.val c + t)
  rw [← yv] at hy
  have h3 := abs_add_le (F32.val (ExecFloat.Binary.fma p c te m) - (F32.val p * F32.val c + t))
    ((F32.val p * F32.val c + t) - t * (1 + R))
  rw [sub_add_sub_cancel] at h3
  norm_num [-abs_mul] at hy hb hT hz h3 ⊢
  linarith only [hy, hb, hT, hz, h3, h0]

/-- A relative error in units of `2^-24` is one in ulps. -/
theorem close_ulp {y Y c : ℝ} {p : ℤ} (hY : 0 < Y) (h : |y - Y| ≤ c * Y) (hc : c ≤ 2 ^ p * 2 ^ (-24 : ℤ)) :
    |y - Y| ≤ 2 ^ p * F32.ulp Y := by
  have h1 := F32.ulp_ge Y
  rw [abs_of_pos hY] at h1
  refine (h.trans (mul_le_mul_of_nonneg_right hc hY.le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The reduction** for any `|x|·256 ≤ 2^15`, in any mode: `k` within one of `256·x`. -/
theorem redAdd_any (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| ≤ 125) :
    ∃ k : ℤ, |k| ≤ 32001 ∧ |F32.val x - k / 256| ≤ 1 / 256 ∧
      (ExecFloat.Binary.toNatBits (redS m 8 x) : ℤ) = wBig 8 + k ∧ F32.Fin32 (redR m 8 x) ∧
      F32.val (redR m 8 x) = Model.roundAt F32.fmt (F32.val x - k / 256) m := by
  obtain ⟨hBf, hBv⟩ := big_spec (b := 8) (by norm_num)
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨hsf, hsv⟩ := addM32_spec m hx hBf (by
    rw [hBv, e8]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12582912 * (1 / 256))]
    have : (125 : ℝ) + 12582912 * (1 / 256) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hhi, this])
  rw [hBv] at hsv
  obtain ⟨k, hk, hkx, -, hs, hbits⟩ := big_round m (b := 8) (by norm_num) (z := F32.val x)
    (by norm_num; linarith only [hhi]) hsv
  obtain ⟨hdf, hdv⟩ := big_sub m (b := 8) (by norm_num) hsf hk hs
  have hd : |F32.val x - k / 256| ≤ 1 / 256 := by
    obtain ⟨a, b⟩ := abs_le.1 hkx
    norm_num at a b
    rw [abs_le]; constructor <;> linarith only [a, b]
  rw [e8, mul_one_div] at hdv
  obtain ⟨hrf, hrv⟩ := subM32_spec m hx hdf (by rw [hdv]; exact hd.trans (by norm_num))
  rw [hdv] at hrv
  refine ⟨k, ?_, hd, hbits, hrf, hrv⟩
  obtain ⟨a, b⟩ := abs_le.1 hd
  obtain ⟨c, d⟩ := abs_le.1 hhi
  have a1 : (k : ℝ) ≤ 32001 := by linarith only [a, d]
  have a2 : (-32001 : ℝ) ≤ k := by linarith only [b, c]
  rw [abs_le]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩

/-- `s - B` in binary32. -/
noncomputable def redD (m : Mode) (s : Binary32) : Binary32 :=
  ExecFloat.Binary.sub s (f32w (wBig 8)) m

/-- **The reduction by one FMA**, in any mode: `k` within one of `256·x·C`, and `s - B = k/256`. -/
theorem redFma_any (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {wC : ℕ} (hCf : F32.Fin32 (f32w wC))
    (hhi : |F32.val x * F32.val (f32w wC)| ≤ 2 ^ 8) :
    ∃ k : ℤ, (ExecFloat.Binary.toNatBits (redFS m 8 wC x) : ℤ) = wBig 8 + k ∧
      |F32.val x * F32.val (f32w wC) - k / 256| ≤ 1 / 256 ∧
      F32.Fin32 (redD m (redFS m 8 wC x)) ∧ F32.val (redD m (redFS m 8 wC x)) = k / 256 := by
  obtain ⟨hBf, hBv⟩ := big_spec (b := 8) (by norm_num)
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  set z := F32.val x * F32.val (f32w wC) with hz
  obtain ⟨hsf, hsv⟩ := fmaM32_spec m hx hCf hBf (by
    rw [hBv, e8, ← hz]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12582912 * (1 / 256))]
    have : (2 : ℝ) ^ 8 + 12582912 * (1 / 256) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hhi, this])
  rw [hBv, ← hz] at hsv
  obtain ⟨k, hk, hkx, -, hs, hbits⟩ := big_round m (b := 8) (by norm_num) (z := z)
    (by norm_num at hhi ⊢; linarith only [hhi]) hsv
  obtain ⟨hdf, hdv⟩ := big_sub m (b := 8) (by norm_num) hsf hk hs
  rw [e8, mul_one_div] at hdv
  refine ⟨k, hbits, ?_, hdf, hdv⟩
  obtain ⟨a, b⟩ := abs_le.1 hkx
  norm_num at a b
  rw [abs_le]; constructor <;> linarith only [a, b]

end Mathri.FastM
