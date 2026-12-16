/-
The promise of the binary32 `pN` `sinpi`, `cospi`, `tanpi` (`Mathri.Pi.F32.PolyFn`): the branches
of `pqF` around the positive path `pqPos` (`Mathri.Pi.F32.PolyPos`), as in `Mathri.Pi.F32.Spec`.
-/
module

public import Mathri.Pi.F32.PolyPos
public import Mathri.Pi.F32.Poly

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (word_abs_toNat)

-- `nf`: with an FMA (`false`) or without (`true`).
variable {nf : Bool}

private theorem pqF_nan (ks kc : Binary32 → Binary32) (wPI : Nat) (fn : PiFn) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (pqF nf ks kc wPI fn x) = true := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra h; exact hx ((F32.fin_iff_word x).2 h)
  have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  unfold pqF
  rw [word_abs_toNat _ hw, hinf]; simp only [hlt, ite_false]
  decide

private theorem pqF_main (ks kc : Binary32 → Binary32) (wPI : Nat) (fn : PiFn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |F32.val x| < 2 ^ 24) :
    pqF nf ks kc wPI fn x = pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (pqPos nf ks kc wPI fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))
        (ExecFloat.Binary.abs x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pqF
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true]
  rw [ax_eq]

private theorem pqF_big (ks kc : Binary32 → Binary32) (wPI : Nat) (fn : PiFn) {x : Binary32}
    (hx : F32.Fin32 x) (hs : ¬ |F32.val x| < 2 ^ 24) :
    pqF nf ks kc wPI fn x = pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  have hfw := (F32.fin_iff_word x).1 hx
  have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by omega
  obtain ⟨hf, hv⟩ := h24_decodes
  have hlt : ¬ ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x4b800000 : Binary32) := by
    rw [F32.lt_iff (F32.abs_fin hx) hf, F32.val_abs hx, hv]; push_cast; exact hs
  unfold pqF
  rw [word_abs_toNat _ hw, hinf]
  simp only [hfinlt, hlt, ite_true, ite_false]

section

variable {ks kc : Binary32 → Binary32} {εs εc εa : ℝ}

/-- **The accuracy off the special points.** -/
private theorem pqF_acc (hK : PQKerOK ks kc εs εc εa) {fn : PiFn} {p : ℤ} (hb : PQBound εs εc εa fn p)
    {x : Binary32} (hx : F32.Fin32 x) (hns : ¬ pifSpecial fn (F32.val x)) :
    Acc32 (some p) (pqF nf ks kc wPI32 fn x) (pifR fn (F32.val x)) := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [pqF_main ks kc wPI32 fn hx hs]
    obtain ⟨haf, -, hav, ha0, ha24⟩ := abs_facts hx hs
    set a := ExecFloat.Binary.abs x
    have hns' : ¬ pifSpecial fn (F32.val a) := hav ▸ pifSpecial_abs hns
    have hacc := pqPos_acc (nf := nf) hK hb haf ha0 ha24 hns'
    by_cases hc : fn = .cos
    · subst hc
      have : pifR .cos (F32.val x) = pifR .cos (F32.val a) := by
        change Real.cos _ = Real.cos _
        rw [hav]; rcases abs_choice (F32.val x) with e | e <;> rw [e]
        rw [mul_neg, Real.cos_neg]
      rw [this]; exact hacc
    · rw [pfSign_eq hc]
      rcases sign_facts hx with ⟨hb', hax, -, -⟩ | ⟨hb', hax, -, -⟩
      · simp only [hb', ↓reduceIte]; rw [← hax]; exact hacc
      · have hb'' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by omega
        simp only [hb'', ↓reduceIte]
        have : F32.val x = -F32.val a := by
          conv_lhs => rw [hax]
          exact F32.val_neg haf
        rw [this, pifR_neg hc]
        exact acc_neg hacc
  · rw [pqF_big ks kc wPI32 fn hx hs]
    obtain ⟨m, hm⟩ := big_even hx hs
    cases fn with
    | sin => exact absurd ⟨2 * m, by rw [hm]; push_cast; ring⟩ hns
    | tan => exact absurd ⟨4 * m, by rw [hm]; push_cast; ring⟩ hns
    | cos => exact acc_one _ (by change Real.cos _ = 1; rw [hm]; exact cos_pi_even m)

/-- `a = |x|` at an integer `x = n`, as a natural number. -/
private theorem abs_nat {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n) :
    F32.val (ExecFloat.Binary.abs x) = (n.natAbs : ℝ) := by
  rw [abs_int hx hn]; push_cast; rw [Nat.cast_natAbs, Int.cast_abs]

/-- `a = |x|` at `x = n + 1/2`, as a natural number plus `1/2`. -/
private theorem abs_nat_half {x : Binary32} (hx : F32.Fin32 x) {n : ℤ} (hn : F32.val x = n + 1 / 2) :
    F32.val (ExecFloat.Binary.abs x) = ((if 0 ≤ n then n else -n - 1).toNat : ℝ) + 1 / 2 := by
  rw [abs_half hx hn]
  have : (0 : ℤ) ≤ if 0 ≤ n then n else -n - 1 := by split_ifs <;> omega
  rw [show ((if 0 ≤ n then n else -n - 1).toNat : ℝ) = ((if 0 ≤ n then n else -n - 1 : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg this]

private theorem pqF_sin_int (hK : PQKerOK ks kc εs εc εa) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pqF nf ks kc wPI32 .sin x) = zeroOf32 x := by
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [pqF_main ks kc wPI32 .sin hx hs]
    obtain ⟨haf, hw31, -, -, ha24⟩ := abs_facts hx hs
    rw [pfSign_word (by decide), pqPos_sin_int hK haf hw31 ha24 (abs_nat hx hn), zeroOf32,
      Nat.zero_xor]
  · rw [pqF_big ks kc wPI32 .sin hx hs]; exact pfBig_word (by decide) x

private theorem pqF_cos_half (hK : PQKerOK ks kc εs εc εa) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pqF nf ks kc wPI32 .cos x) = 0 := by
  have hs := half_small hx hn
  rw [pqF_main ks kc wPI32 .cos hx hs]
  obtain ⟨haf, -, -, -, -⟩ := abs_facts hx hs
  exact pqPos_cos_half hK haf (abs_nat_half hx hn)

private theorem pqF_tan_int (hK : PQKerOK ks kc εs εc εa) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (pqF nf ks kc wPI32 .tan x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := F32.bits32_lt x; omega
  by_cases hs : |F32.val x| < 2 ^ 24
  · rw [pqF_main ks kc wPI32 .tan hx hs]
    obtain ⟨haf, hw31, -, -, ha24⟩ := abs_facts hx hs
    rw [pfSign_word (by decide), pqPos_tan_int hK haf hw31 ha24 (abs_nat hx hn),
      xor_sign _ _ (Nat.mod_lt _ (by norm_num)) hs01]
    omega
  · rw [pqF_big ks kc wPI32 .tan hx hs, pfBig_word (by decide) x, zeroOf32]
    obtain ⟨m, hm⟩ := big_even hx hs
    have hnm : n = 2 * m := by
      have : ((n : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    have : n.natAbs % 2 = 0 := by omega
    omega

private theorem pqF_tan_half (hK : PQKerOK ks kc εs εc εa) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (pqF nf ks kc wPI32 .tan x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  have hs := half_small hx hn
  rw [pqF_main ks kc wPI32 .tan hx hs]
  obtain ⟨haf, -, -, -, -⟩ := abs_facts hx hs
  rw [pfSign_word (by decide), pqPos_tan_half hK haf (abs_nat_half hx hn)]
  set k : ℤ := if 0 ≤ n then n else -n - 1 with hk
  have hk2 : k.toNat % 2 < 2 := Nat.mod_lt _ (by norm_num)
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

/-- **The promise of the binary32 `pN` `sinpi`, `cospi`, `tanpi`** (`PiSpec32`). -/
theorem pqFn_spec {ksIR kcIR : {Γ : List Ty} → Exp (.f32 :: Γ) .f32} (hs : PKerIR ksIR ks)
    (hc : PKerIR kcIR kc) (hK : PQKerOK ks kc εs εc εa) {fn : PiFn} {p : ℤ}
    (hb : PQBound εs εc εa fn p) (name : String) :
    PiSpec32 fn (pqFn nf ksIR kcIR wPI32 fn name).run (some p) := by
  have hrun : ∀ x, (pqFn nf ksIR kcIR wPI32 fn name).run x = pqF nf ks kc wPI32 fn x :=
    pqFn_run hs hc nf wPI32 fn name
  have hnan : ∀ x : Binary32, ¬ F32.Fin32 x →
      ExecFloat.Binary.isNaN ((pqFn nf ksIR kcIR wPI32 fn name).run x) = true := fun x hx => by
    rw [hrun]; exact pqF_nan ks kc wPI32 fn hx
  cases fn with
  | sin =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pqF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pqF_sin_int hK hx hn
  | cos =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pqF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pqF_cos_half hK hx hn
  | tan =>
    refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, hnan⟩
    · rw [hrun]; exact pqF_acc hK hb hx (fun ⟨m, hm⟩ => hn m hm)
    · rw [hrun]; exact pqF_tan_int hK hx hn
    · rw [hrun]; exact pqF_tan_half hK hx hn

/-! ## The kernels of `Mathri.Pi.F32.Poly` meet `PQKerOK` -/

/-- `sinPK` and `cosPK` meet `PQKerOK` given the three `interval` checks (`hsin`, `hcr`, `hca`) and
coefficients of magnitude at most 8. -/
theorem pqKerOK_of {PH PL c c' : Binary32} {cs cs' : List Binary32} (hPH : F32.Fin32 PH)
    (hPL : F32.Fin32 PL) (hPH4 : |F32.val PH| ≤ 4) (hPL1 : |F32.val PL| ≤ 1) (hc : F32.Fin32 c)
    (hcs : ∀ d ∈ cs, F32.Fin32 d) (hc' : F32.Fin32 c') (hcs' : ∀ d ∈ cs', F32.Fin32 d)
    (h8 : |F32.val c| ≤ 8 ∧ (∀ d ∈ cs.map F32.val, |d| ≤ 8) ∧ |F32.val c'| ≤ 8 ∧
      ∀ d ∈ cs'.map F32.val, |d| ≤ 8)
    {N M : ℕ} {εs εc εa : ℝ} (hεs : 0 ≤ εs ∧ εs ≤ 2 ^ (-20 : ℤ))
    (hεc : 0 ≤ εc ∧ εc ≤ 2 ^ (-20 : ℤ)) (hεa : 0 ≤ εa)
    (hsin : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      sA (F32.val PH) (F32.val PL) (F32.val c) (cs.map F32.val) S +
          sB (F32.val c) (cs.map F32.val) S / (1 / 549755813888) +
        (|F32.val PH + F32.val PL - Real.pi| +
          |S * Kernel.hornerR S (F32.val c) (cs.map F32.val) - piSinT N S| +
          Real.pi ^ (2 * N + 3) * (1 / 16) ^ (N + 1) / ((2 * N + 3).factorial : ℝ)) ≤
        εs * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)))
    (hcr : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      Kernel.hornerE S (Kernel.kEs S) 1 (F32.val c' :: cs'.map F32.val) +
        (|S * Kernel.hornerR S (F32.val c') (cs'.map F32.val) - piCosT M S| +
          Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ)) ≤
        εc * (1 - Real.pi ^ 2 * S / 2))
    (hca : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      Kernel.hornerE S (Kernel.kEs S) 1 (F32.val c' :: cs'.map F32.val) +
        (|S * Kernel.hornerR S (F32.val c') (cs'.map F32.val) - piCosT M S| +
          Real.pi ^ (2 * M + 2) * (1 / 16) ^ (M + 1) / ((2 * M + 2).factorial : ℝ)) ≤ εa) :
    PQKerOK (sinPK PH PL c cs) (cosPK (ExecFloat.Binary.ofNatBits 0x3f800000) c' cs')
      εs εc εa := by
  obtain ⟨hONE, hONEv⟩ := one_decodes
  push_cast at hONEv
  obtain ⟨h8c, h8cs, h8c', h8cs'⟩ := h8
  have hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16), sSafe (F32.val c) (cs.map F32.val) S :=
    fun S hS => sSafe_of_le8 h8c h8cs hS.1 hS.2
  have h8' : ∀ d ∈ F32.val c' :: cs'.map F32.val, |d| ≤ 8 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h8c'
    · exact h8cs' d hd
  have hcsafe : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
      Kernel.hornerSafe S (Kernel.kEs S) 1 (F32.val c' :: cs'.map F32.val) :=
    fun S hS => (horner_le8 hS.1 hS.2 1 _ (by norm_num) h8').2.2
  refine ⟨fun r hr h0 => sinPK_zero hPH hPL hc hcs (hsafe 0 ⟨le_rfl, by norm_num⟩) hr h0,
    fun r hr hlo hhi => sinPK_rel hPH hPL hPH4 hPL1 hc hcs (rlo := 1 / 549755813888)
      (by norm_num) hεs.1 hsafe hsin hr (by
        rw [show (2 : ℝ) ^ (-39 : ℤ) = 1 / 549755813888 by norm_num] at hlo; exact hlo) hhi,
    fun r hr hhi => ?_, fun r hr h0 => ?_, hεs.1, hεs.2, hεc.1, hεc.2, hεa⟩
  · obtain ⟨hf, hrel⟩ := cosPK_rel hONE hONEv hc' hcs' hεc.1 hcsafe hcr hr hhi
    exact ⟨hf, hrel, (cosPK_abs hONE hONEv hc' hcs' hcsafe hca hr hhi).2⟩
  · rw [(cosPK_zero hONE hc' hcs' (by rw [hONEv]; exact hcsafe 0 ⟨le_rfl, by norm_num⟩) hr h0).2,
      hONEv]

end

end Mathri.Pi
