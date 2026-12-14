/-
**`mathri_{sin,cos,tan}pif_p0` keep their promise in every rounding mode** with a kernel `k`
with the rounding error `PfKerOK` in every mode and the zero check `pfZeroOKG` (`pfFnG_spec`): with
FMA and without, faithful off the zeros and poles, and the IEEE words there. The shell of
`Mathri.Pi.pfFG` around a positive path that is faithful (`PosOKGG.acc`) and gives the words of
`pfExact` at the multiples of `1/2` (`PosOKGG.grid`), as in `Mathri.Pi.pfFnW_spec`; the proofs
follow `Mathri.Pi.pfF_acc` and its neighbours.
-/
module

public import Mathri.Pi.F32.P0.Pos

@[expose] public section

namespace Mathri.Pi

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.TMD Mathri.F64 FloatLib.Floats
open Mathri.F32 (word_abs_toNat)
open FloatLib.Floats.Formats.BinaryInterchange

/-- What the shell needs of a positive path `pos` at `0 ≤ a < 2^24`. -/
structure PosOKG (pos : Binary32 → Binary32) (fn : PiFn) : Prop where
  acc : ∀ a : Binary32, F32.Fin32 a → 0 ≤ F32.val a → F32.val a < 2 ^ 24 →
    ¬ pifSpecial fn (F32.val a) → Acc32 (some 0) (pos a) (pifR fn (F32.val a))
  grid : ∀ a : Binary32, F32.Fin32 a → 0 ≤ F32.val a → F32.val a < 2 ^ 24 → ∀ (L : ℤ) (w : ℕ),
    128 * F32.val a = L → (fn, (L % 256).toNat, w) ∈ pfExact →
    ExecFloat.Binary.toNatBits (pos a) = w

private theorem pfFG_nan (pos : Binary32 → Binary32) (fn : PiFn) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (pfFG pos fn x) = true := by
  have hw := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  unfold pfFG
  rw [word_abs_toNat _ hw, hinf]; simp only [hlt, ite_false]
  decide

private theorem pfFG_main (pos : Binary32 → Binary32) (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x)
    (hs : |F32.val x| < 2 ^ 24) :
    pfFG pos fn x = pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (pos (ExecFloat.Binary.abs x)) := by
  have hw := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pfFG
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true]

private theorem pfFG_big (pos : Binary32 → Binary32) (fn : PiFn) {x : Binary32} (hx : F32.Fin32 x)
    (hs : ¬ |F32.val x| < 2 ^ 24) :
    pfFG pos fn x = pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have hw := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pfFG
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true, ite_false]

/-- **The accuracy off the special points.** -/
private theorem pfFG_acc {pos : Binary32 → Binary32} {fn : PiFn} (h : PosOKG pos fn) {x : Binary32}
    (hx : F32.Fin32 x) (hns : ¬ pifSpecial fn (F32.val x)) :
    Acc32 (some 0) (pfFG pos fn x) (pifR fn (F32.val x)) := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [pfFG_main pos fn hx hs]
    obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
    set a := ExecFloat.Binary.abs x
    have hns' : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
    have hacc := h.acc a haf ha0 ha24 hns'
    by_cases hc : fn = .cos
    · subst hc
      have : pifR .cos (F32.val x) = pifR .cos (F32.val a) := by
        change Real.cos _ = Real.cos _
        rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
        rw [mul_neg, Real.cos_neg]
      rw [this]; exact hacc
    · rw [pfSign_eq hc]
      rcases sign_facts hx with ⟨hb, hax, -, -⟩ | ⟨hb, hax, -, -⟩
      · simp only [hb, ↓reduceIte]; rw [← hax]; exact hacc
      · have hb' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
        simp only [hb', ↓reduceIte]
        have : F32.val x = -F32.val a := by
          conv_lhs => rw [hax]
          exact F32.val_neg haf
        rw [this, pifR_neg hc]
        exact acc_neg hacc
  · rw [pfFG_big pos fn hx hs]
    obtain ⟨m, hm⟩ := big_even hx hs
    cases fn with
    | sin => exact absurd ⟨2 * m, by rw [hm]; push_cast; ring⟩ hns
    | tan => exact absurd ⟨4 * m, by rw [hm]; push_cast; ring⟩ hns
    | cos => exact acc_one _ (by change Real.cos _ = 1; rw [hm]; exact cos_pi_even m)

/-- The word on the main path at a multiple `a = L/128`. -/
private theorem pfFG_grid {pos : Binary32 → Binary32} {fn : PiFn} (h : PosOKG pos fn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24)
    {L : ℤ} (hL : 128 * F32.val (ExecFloat.Binary.abs x) = L) {w : Nat}
    (hmem : (fn, (L % 256).toNat, w) ∈ pfExact) :
    ExecFloat.Binary.toNatBits (pfFG pos fn x) =
      if fn = .cos then w else w ^^^ (ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31) := by
  rw [pfFG_main pos fn hx hs]
  obtain ⟨haf, -, -, ha0, ha24⟩ := abs_facts hx hs
  have hw := h.grid _ haf ha0 ha24 L w hL hmem
  by_cases hc : fn = .cos
  · subst hc; simp only [↓reduceIte]; exact hw
  · simp only [hc, ↓reduceIte]; rw [pfSign_word hc, hw]

private theorem pfFG_sin_int {pos : Binary32 → Binary32} (h : PosOKG pos .sin) {x : Binary32}
    (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pfFG pos .sin x) = zeroOf32 x := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨hL, hi, -⟩ := int_entry hx hn
    have hmem : (PiFn.sin, ((128 * (n.natAbs : ℤ)) % 256).toNat, 0) ∈ pfExact := by
      rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact]
    rw [pfFG_grid h hx hs hL hmem]
    simp [zeroOf32]
  · rw [pfFG_big pos .sin hx hs]; exact pfBig_word (by decide) x

private theorem pfFG_cos_half {pos : Binary32 → Binary32} (h : PosOKG pos .cos) {x : Binary32}
    (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pfFG pos .cos x) = 0 := by
  obtain ⟨hL, hi, -⟩ := half_entry hx hn
  have hmem : (PiFn.cos, ((128 * (if 0 ≤ n then n else -n - 1) + 64) % 256).toNat, 0) ∈ pfExact := by
    rw [hi]
    rcases Int.emod_two_eq_zero_or_one (if 0 ≤ n then n else -n - 1) with e | e <;> rw [e] <;>
      simp [pfExact]
  rw [pfFG_grid h hx (half_small hx hn) hL hmem]
  simp

private theorem pfFG_tan_int {pos : Binary32 → Binary32} (h : PosOKG pos .tan) {x : Binary32}
    (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pfFG pos .tan x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := F32.bits32_lt x; omega
  by_cases hs : |F32.val x| < 2 ^ 24
  · obtain ⟨hL, hi, -⟩ := int_entry hx hn
    have hmem : (PiFn.tan, ((128 * (n.natAbs : ℤ)) % 256).toNat, n.natAbs % 2 * 2 ^ 31) ∈
        pfExact := by
      rw [hi]; rcases Nat.mod_two_eq_zero_or_one n.natAbs with e | e <;> rw [e] <;> simp [pfExact]
    rw [pfFG_grid h hx hs hL hmem]
    simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
    rw [xor_sign _ _ (Nat.mod_lt _ (by norm_num)) hs01]
    omega
  · rw [pfFG_big pos .tan hx hs, pfBig_word (by decide) x, zeroOf32]
    obtain ⟨m, hm⟩ := big_even hx hs
    have hnm : n = 2 * m := by
      have : ((n : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    have : n.natAbs % 2 = 0 := by omega
    omega

private theorem pfFG_tan_half {pos : Binary32 → Binary32} (h : PosOKG pos .tan) {x : Binary32}
    (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pfFG pos .tan x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  obtain ⟨hL, hi, -⟩ := half_entry hx hn
  set k : ℤ := if 0 ≤ n then n else -n - 1 with hk
  have hmem : (PiFn.tan, ((128 * k + 64) % 256).toNat, 0x7f800000 + (k % 2).toNat * 2 ^ 31) ∈
      pfExact := by
    rw [hi]
    rcases Int.emod_two_eq_zero_or_one k with e | e <;> rw [e] <;> simp [pfExact]
  rw [pfFG_grid h hx (half_small hx hn) hL hmem]
  simp only [show PiFn.tan ≠ .cos by decide, ↓reduceIte]
  have hk2 : (k % 2).toNat < 2 := by omega
  rcases sign_facts hx with ⟨-, -, s, hv⟩ | ⟨-, -, s, hv⟩ <;> rw [s]
  · have : (-1 : ℝ) < n := by rw [hn] at hv; linarith
    have : (-1 : ℤ) < n := by exact_mod_cast this
    have hkn : k = n := by rw [hk]; simp only [show 0 ≤ n by omega, ↓reduceIte]
    rw [zero_mul, Nat.xor_zero]
    omega
  · have : (n : ℝ) < 0 := by rw [hn] at hv; linarith
    have : n < 0 := by exact_mod_cast this
    have hkn : k = -n - 1 := by rw [hk]; simp only [show ¬ 0 ≤ n by omega, ↓reduceIte]
    rw [xor_inf _ 1 hk2 (by norm_num)]
    omega

/-- The promise of the shell around a positive path with `PosOKG`. -/
private theorem pfFG_spec {pos : Binary32 → Binary32} {fn : PiFn} (h : PosOKG pos fn) :
    PiSpec32 fn (pfFG pos fn) (some 0) := by
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (pfFG pos fn x) = true :=
    fun x hx => pfFG_nan pos fn hx
  cases fn with
  | sin =>
    exact ⟨fun x hx hn => pfFG_acc h hx (fun ⟨m, hm⟩ => hn m hm),
      fun x hx n hn => pfFG_sin_int h hx hn, hnan⟩
  | cos =>
    exact ⟨fun x hx hn => pfFG_acc h hx (fun ⟨m, hm⟩ => hn m hm),
      fun x hx n hn => pfFG_cos_half h hx hn, hnan⟩
  | tan =>
    exact ⟨fun x hx hn => pfFG_acc h hx (fun ⟨m, hm⟩ => hn m hm),
      fun x hx n hn => pfFG_tan_int h hx hn, fun x hx n hn => pfFG_tan_half h hx hn, hnan⟩

/-- **`mathri_{sin,cos,tan}pif_p0` with the kernel `k` keep their promise in the mode `m`**
(faithful). -/
theorem pfFnG_spec (m : Mode) {k : KerImpl} (hKR : ∀ m, PfKerOK (k.F m)) {P : CRTab} {W : CRWords}
    (hI : CRInst P W) (hSN : W.SN.length = 256) (hCS : W.CS.length = 256) (hZ : pfZeroOKG k W)
    (fn : PiFn) (name : String) : PiSpec32 fn ((pfFnG k W fn name).runM m) (some 0) := by
  have e : (pfFnG k W fn name).runM m = pfFG (pfPosGM m (k.F m) W fn) fn :=
    funext (pfFnG_runM m k W fn name)
  rw [e]
  exact pfFG_spec ⟨fun a ha h0 h24 hns => pfPosGM_acc m (hKR m) hI fn ha h0 h24 hns,
    fun a ha h0 h24 L w hL hmem => pfPosGM_grid m hSN hCS hZ ha h0 h24 hL hmem⟩

/-- The same in round-to-nearest, as `Fn1.run`. -/
theorem pfFnG_spec_rn {k : KerImpl} (hKR : ∀ m, PfKerOK (k.F m)) {P : CRTab} {W : CRWords}
    (hI : CRInst P W) (hSN : W.SN.length = 256) (hCS : W.CS.length = 256) (hZ : pfZeroOKG k W)
    (fn : PiFn) (name : String) : PiSpec32 fn (pfFnG k W fn name).run (some 0) := by
  have := pfFnG_spec .nearest hKR hI hSN hCS hZ fn name
  rwa [show (pfFnG k W fn name).runM .nearest = (pfFnG k W fn name).run from
    funext (Fn1.runM_nearest _)] at this

end Mathri.Pi
