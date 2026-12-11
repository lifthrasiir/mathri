/-
The statements of the axioms `Mathri.TMD.sinhf_tmd`, `coshf_tmd` and `tanhf_tmd`, proved in the
kernel (`sinhf_tmd_proved`, `coshf_tmd_proved`, `tanhf_tmd_proved`): every finite binary32 `x` of the
domain, `+0 ≤ x` below the overflow threshold (below `10` for `tanh`), is a hard case of
`Mathri.TMD.sinhfHard` (`coshfHard`, `tanhfHard`), lies in a region of `Mathri.Sinh.F32.CR.Cert`
(`TanhCert`), or is below `2^-13` (`Mathri.Sinh.F32.CR.TMDNear`, `TanhTMDNear`).

The default build keeps the axioms: the certificates take several minutes of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axioms.
-/
import Mathri.Sinh.F32.CR.TMDNear
import Mathri.Sinh.F32.CR.TanhTMDNear
import Mathri.Sinh.F32.CR.TMD
import Mathri.F32.Cmp
import Mathri.Sin.F32.CWFn

namespace Mathri.Sinh.F32.CR

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem lookup_mem {hard : List (ℕ × ℕ)} {w y : ℕ} (h : hard.lookup w = some y) :
    (w, y) ∈ hard := by
  induction hard with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hw : w = a
    · subst hw; simp [List.lookup] at h; subst h; simp
    · have : (w == a) = false := by simpa using hw
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The blocks of the regions `k = 0 … 19`. -/
def nbList : List ℕ := List.replicate 19 128 ++ [51]

theorem nb_lt : ∀ k < 19, nbList.getD k 0 = 128 := by decide

/-- The regions of one function (`sinh` or `cosh`) and its hard cases, as the index states them. -/
structure Family (sg : Bool) (c : ℕ) (hard : List (ℕ × ℕ)) where
  reg : ℕ → RegionH
  kp : ℕ → ℕ
  kn : ℕ → ℕ
  cells : List Cert.HardCell
  regions : ∀ k, k ≤ 19 → Cert.HypOK (reg k) sg c k (kp k) (kn k) ∧ (reg k).nb = nbList.getD k 0 ∧
    ∀ J ∈ (reg k).hard, (hard.lookup ((k + 114) * 2 ^ 23 + J)).isSome
  ok : cells.all (fun c => decide (c.k ≤ 19) && (reg c.k).hardOK c.J c.dd c.N c.E &&
    Mathri.Sin.decodes c.w (((2 ^ 23 + c.J : ℕ) : ℚ) * 2 ^ c.k / 2 ^ 36) &&
    Mathri.Sin.decodes c.y ((c.N : ℚ) * 2 ^ ulpE ((c.E : ℤ) - 151 + c.dd))) = true
  cover : hard.all (fun p => cells.any (fun c => c.w == p.1 && c.y == p.2)) = true

def sinhFam : Family false 28 sinhfHard :=
  ⟨Cert.sinh, Cert.sinhkp, Cert.sinhkn, Cert.sinhCells, Cert.sinh_spec, Cert.sinhCells_ok,
    Cert.sinhCells_cover⟩

def coshFam : Family true 6 coshfHard :=
  ⟨Cert.cosh, Cert.coshkp, Cert.coshkn, Cert.coshCells, Cert.cosh_spec, Cert.coshCells_ok,
    Cert.coshCells_cover⟩

/-- The hard cases, each from its lane checked with no margin. -/
theorem hard_word {sg : Bool} {c : ℕ} {hard : List (ℕ × ℕ)} (F : Family sg c hard) (x : Binary32)
    {y : ℕ} (hl : hard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (hyp sg (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 F.cover _ (lookup_mem hl)
  obtain ⟨cc, hc, hcw⟩ := List.any_eq_true.1 hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  obtain ⟨hw, hy⟩ := hcw
  have hok := List.all_eq_true.1 F.ok cc hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hk, hh⟩, hdw⟩, hdy⟩ := hok
  have hx : x = ExecFloat.Binary.ofNatBits cc.w := by
    rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, (Mathri.Sin.of_decodes hdw).2, ← hy, (Mathri.Sin.of_decodes hdy).2]
  have := round_region (F.regions cc.k hk).1 hh
  push_cast at this ⊢
  exact this

/-- A word below `114·2^23`: `0 ≤ x ≤ 2^-13`, a subnormal `F·2^-149` or a normal `M·2^ulp`. -/
theorem small_word (x : Binary32) (hx : Fin32 x) (hw : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23) :
    (∃ F : ℕ, F < 2 ^ 23 ∧ ∃ K : ℤ, K = -149 ∧ val x = F * 2 ^ K) ∨
      ∃ M : ℕ, ∃ KB : ℤ, 2 ^ 23 ≤ M ∧ M < 2 ^ 24 ∧ -126 ≤ KB ∧
        (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13 ∧ val x = M * 2 ^ ulpE KB := by
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · left
    refine ⟨ExecFloat.Binary.toNatBits x % 2 ^ 23, Nat.mod_lt _ (Nat.two_pow_pos 23), -149, rfl, ?_⟩
    rw [val_of_word_sub x hE0]; simp only [hS, ↓reduceIte, one_mul]
  · right
    have hv := val_of_word x hx hE0
    simp only [hS, ↓reduceIte, one_mul] at hv
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv
    refine ⟨2 ^ 23 + w % 2 ^ 23, ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 127, by omega, by omega,
      by omega, ?_, ?_⟩
    · have hu : ulpE (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 127) = ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 := by
        unfold ulpE; omega
      rw [hu]
      have hM : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
        have : 2 ^ 23 + w % 2 ^ 23 ≤ 2 ^ 24 := by omega
        exact_mod_cast this
      have hq : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 2 ^ (-37 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc _ ≤ (2 : ℝ) ^ 24 * 2 ^ (-37 : ℤ) := mul_le_mul hM hq (by positivity) (by positivity)
        _ = _ := by norm_num
    · rw [hv]; congr 2; unfold ulpE; omega

theorem small_sinh {c : ℕ} (hc : c ≤ 2 ^ 20) (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23) : Good false c (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]; exact sinh_small_sub hc hF hK
  · rw [hv]; exact sinh_small_normal hc hM1 hM2 hKB hle

theorem small_cosh {c : ℕ} (hc : c ≤ 2 ^ 20) (x : Binary32) (hx : Fin32 x)
    (hw : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23) : Good true c (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]
    have hs : (2 : ℝ) ^ K ≤ 2 ^ (-36 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hF' : (F : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hF.le
    have hK0 := two_zpow_pos' K
    apply good_small_cosh hc (mul_nonneg (Nat.cast_nonneg _) hK0.le)
    calc (F : ℝ) * 2 ^ K ≤ 2 ^ 23 * 2 ^ (-36 : ℤ) := mul_le_mul hF' hs hK0.le (by positivity)
      _ = _ := by norm_num
  · rw [hv]; exact good_small_cosh hc (by positivity) hle

/-- Every input of the domain outside the hard cases. -/
theorem good_word {sg : Bool} {c : ℕ} {hard : List (ℕ × ℕ)} (F : Family sg c hard)
    (hc : c ≤ 2 ^ 20)
    (hsmall : ∀ x : Binary32, Fin32 x → ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23 →
      Good sg c (val x))
    (x : Binary32) (hx : Fin32 x) (hdom : ExecFloat.Binary.toNatBits x < 0x42b2d4fd)
    (hl : hard.lookup (ExecFloat.Binary.toNatBits x) = none) : Good sg c (val x) := by
  by_cases hs : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23
  · exact hsmall x hx hs
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  have hv := val_of_word x hx hE0
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  simp only [hS, ↓reduceIte, one_mul] at hv
  generalize ExecFloat.Binary.toNatBits x = w at hs hE0 hv hdom hl
  set k := w / 2 ^ 23 % 256 - 114 with hkdef
  have hk : k ≤ 19 := by omega
  have hz : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) = 2 ^ k / 2 ^ 36 := by
    rw [show ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 = (k : ℤ) - 36 by omega, zpow_sub₀ (by norm_num)]
    norm_num
  rw [hz, ← mul_div_assoc] at hv
  obtain ⟨hok, hnb, hhard⟩ := F.regions k hk
  rw [hv]
  apply good_region hok hc (J := w % 2 ^ 23)
  · rw [hnb]
    rcases Nat.lt_or_ge k 19 with h | h
    · rw [nb_lt k h]; omega
    · have hk19 : k = 19 := by omega
      rw [hk19]; simp [nbList]; omega
  · intro hm
    have := hhard _ hm
    rw [show (k + 114) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
    simp at this

/-! ## `tanh` -/

theorem small_tanh (x : Binary32) (hx : Fin32 x) (hw : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23) :
    GoodT (val x) := by
  rcases small_word x hx hw with ⟨F, hF, K, hK, hv⟩ | ⟨M, KB, hM1, hM2, hKB, hle, hv⟩
  · rw [hv]; exact tanh_small_sub hF hK
  · rw [hv]; exact tanh_small_normal hM1 hM2 hKB hle

/-- The hard cases of `tanh`, each from its lane checked with no margin. -/
theorem hard_word_tanh (x : Binary32) {y : ℕ}
    (hl : tanhfHard.lookup (ExecFloat.Binary.toNatBits x) = some y) :
    Model.roundAt fmt (Real.tanh (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32) := by
  have hm := List.all_eq_true.1 TanhCert.tanhCells_cover _ (lookup_mem hl)
  obtain ⟨cc, hc, hcw⟩ := List.any_eq_true.1 hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  obtain ⟨hw, hy⟩ := hcw
  have hok := List.all_eq_true.1 TanhCert.tanhCells_ok cc hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hk, hh⟩, hdw⟩, hdy⟩ := hok
  have hx : x = ExecFloat.Binary.ofNatBits cc.w := by
    rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx, (Mathri.Sin.of_decodes hdw).2, ← hy, (Mathri.Sin.of_decodes hdy).2]
  have := round_tanh_region (TanhCert.tanh_spec cc.k hk).1 hh
  push_cast at this ⊢
  exact this

theorem tanh_lanes : ∀ k ≤ 16, [8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608,
    8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608, 8388608,
    2097152].getD k 0 = if k < 16 then 2 ^ 23 else 2 ^ 21 := by decide

/-- Every input of the domain of `tanh` outside the hard cases. -/
theorem good_word_tanh (x : Binary32) (hx : Fin32 x)
    (hdom : ExecFloat.Binary.toNatBits x < 0x41200000)
    (hl : tanhfHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodT (val x) := by
  by_cases hs : ExecFloat.Binary.toNatBits x < 114 * 2 ^ 23
  · exact small_tanh x hx hs
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  have hv := val_of_word x hx hE0
  have hS : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  simp only [hS, ↓reduceIte, one_mul] at hv
  generalize ExecFloat.Binary.toNatBits x = w at hs hE0 hv hdom hl
  set k := w / 2 ^ 23 % 256 - 114 with hkdef
  have hk : k ≤ 16 := by omega
  have hz : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) = 2 ^ k / 2 ^ 36 := by
    rw [show ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 = (k : ℤ) - 36 by omega, zpow_sub₀ (by norm_num)]
    norm_num
  rw [hz, ← mul_div_assoc] at hv
  obtain ⟨hok, hnb, hhard⟩ := TanhCert.tanh_spec k hk
  rw [hv]
  apply good_tanh_region hok (J := w % 2 ^ 23)
  · rw [hnb, tanh_lanes k hk]
    split <;> omega
  · intro hm
    have := hhard _ hm
    rw [show (k + 114) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
    simp at this

end Mathri.Sinh.F32.CR

namespace Mathri.TMD

open Mathri.Sinh.F32.CR

/-- **The statement of the axiom `sinhf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem sinhf_tmd_proved : HypTMD 28 Real.sinh (· < 0x42b2d4fd) sinhfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    simpa [hyp] using hard_word sinhFam x hy
  · rename_i hy
    simpa [Good, hyp] using good_word sinhFam (by norm_num) (small_sinh (by norm_num)) x hx hdom hy

/-- **The statement of the axiom `coshf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem coshf_tmd_proved : HypTMD 6 Real.cosh (· < 0x42b2d4fd) coshfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    simpa [hyp] using hard_word coshFam x hy
  · rename_i hy
    simpa [Good, hyp] using good_word coshFam (by norm_num) (small_cosh (by norm_num)) x hx hdom hy

/-- **The statement of the axiom `tanhf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem tanhf_tmd_proved : HypTMD 36 Real.tanh (· < 0x41200000) tanhfHard := by
  intro x hx hdom
  split
  · rename_i y hy
    exact hard_word_tanh x hy
  · rename_i hy
    simpa [GoodT] using good_word_tanh x hx hdom hy

end Mathri.TMD
