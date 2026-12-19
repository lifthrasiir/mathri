/-
**The interval CellPoly `tanpif` keeps the interval promise in every mode** (`ptInTanFn_spec`):
the cases of `ptTanF_spec` with ends for the roundings (`Mathri.Pi.F32.IN.CellTanRound`), `[±1, ±1]`
at the odd multiples of `1/4` (`rs = rc`), and at the multiples of `1/2` both ends at the result
of `tanpif_cr` (`pt_in_both`).
-/
module

public import Mathri.Pi.F32.IN.CellTanRound
public import Mathri.Pi.F32.IN.CellTanTiny
public import Mathri.Pi.F32.IN.CellSpec
public import Mathri.Pi.F32.CR.CellPoly.TanSpec
public import Mathri.Pi.Spec
import Mathri.F32.EndsX
import Mathri.F32.Ops
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

private theorem sgn_cases (sg : BitVec 32) : pcSgn sg = 1 ∨ pcSgn sg = -1 := by
  unfold pcSgn; split_ifs <;> simp

/-! ## The branch -/

theorem ptBranchIn_quot (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs)
    (hcf : Fin64 rc) (hs : 0 < val rs) (hc : 0 < val rc)
    (hne : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits rs) ≠
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits rc)) (sgS sgC : BitVec 32) :
    ptBranchIn m P rs rc sgS sgC = F32.tail2FM m (pcSigned (sgS ^^^ sgC) (ptQuot m P rs rc)) := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranchIn
  simp only [lt_iff z0f hsf, lt_iff z0f hcf, z0v, hs, hc, hne, ↓reduceIte]

theorem ptBranchIn_quarter (m : Mode) (P : PCPoly) {rs : Binary64} (hsf : Fin64 rs)
    (hs : 0 < val rs) (sgS sgC : BitVec 32) :
    ptBranchIn m P rs rs sgS sgC = pcBoth (pcOne (sgS ^^^ sgC)) := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranchIn
  simp only [lt_iff z0f hsf, z0v, hs, ↓reduceIte]

theorem ptBranchIn_zero (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs)
    (hs : val rs = 0) (sgS sgC : BitVec 32) :
    ptBranchIn m P rs rc sgS sgC = pcBoth (ptSpecial false sgS) := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranchIn
  simp only [lt_iff z0f hsf, z0v, hs, lt_irrefl, ↓reduceIte]

theorem ptBranchIn_pole (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs)
    (hcf : Fin64 rc) (hs : 0 < val rs) (hc : val rc = 0) (sgS sgC : BitVec 32) :
    ptBranchIn m P rs rc sgS sgC = pcBoth (ptSpecial true sgS) := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranchIn
  simp only [lt_iff z0f hsf, lt_iff z0f hcf, z0v, hs, hc, lt_irrefl, ↓reduceIte]

theorem ptInTanC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    ptInTanC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff then
        F32.tail2FM m (mul64M m (extM m x) (f64w wPCPi))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 then
        ptBranchIn m P (pcRS m x) (pcRC m x)
          (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) (pcSgC m x)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        pcBoth (ptSpecial false (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31))
      else F32.endsW 0x7fc00000#32 0x7fc00000#32 := by
  unfold ptInTanC
  simp only [show (0x30ffffff#32).toNat = 0x30ffffff from rfl,
    pc_tiny_word x 0x30ffffff (by norm_num), pc_ax, show (0x4b800000#32).toNat = 0x4b800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

/-- Equal reductions `1/2 - |1/2 - |t||` and `|1/2 - |t||` make `4t` an integer. -/
private theorem quarter_of_eq {A : ℝ} {K : ℤ}
    (h : 1 / 2 - abs (1 / 2 - |A - K|) = abs (1 / 2 - |A - K|)) : ∃ k : ℤ, 4 * A = k := by
  have hB : abs (1 / 2 - |A - K|) = 1 / 4 := by linarith only [h]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hB with e | e
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 (show |A - K| = 1 / 4 by linarith only [e])
      with f | f
    · exact ⟨4 * K + 1, by push_cast; linarith only [f]⟩
    · exact ⟨4 * K - 1, by push_cast; linarith only [f]⟩
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4)).1 (show |A - K| = 3 / 4 by linarith only [e])
      with f | f
    · exact ⟨4 * K + 3, by push_cast; linarith only [f]⟩
    · exact ⟨4 * K - 3, by push_cast; linarith only [f]⟩

/-- `4|x|` an integer makes `4x` one. -/
private theorem quarter_of_abs {X : ℝ} (h : ∃ k : ℤ, 4 * |X| = k) : ∃ k : ℤ, 4 * X = k := by
  obtain ⟨k, hk⟩ := h
  rcases abs_choice X with e | e <;> rw [e] at hk
  · exact ⟨k, hk⟩
  · exact ⟨-k, by push_cast; linarith only [hk]⟩

/-! ## At the multiples of `1/2`: the result of `tanpif_cr` at both ends -/

set_option maxHeartbeats 1000000 in
theorem pt_in_both {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {k : ℤ}
    (hk : 2 * F32.val x = k) : ptInTanF m P E x = pcBoth (ptTanF m P E x) := by
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  unfold ptInTanF ptTanF
  rcases pcExcIn_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptInTanC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  swap
  · exact absurd (by push_cast; linarith only [hk])
      (pt_exc_q h.excOK hp (pt_exc_word h.excOK hp hpw) (2 * k))
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x) with
    ⟨he', -⟩ | ⟨p, hp, hpw, -⟩
  swap
  · exact absurd (by push_cast; linarith only [hk])
      (pt_exc_q h.excOK hp (pt_exc_word h.excOK hp hpw) (2 * k))
  rw [he, he', ptInTanC_eq, ptTanC_eq]
  by_cases ht : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
  · exfalso
    have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ht; omega
    have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
      rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
    have hk0 : k ≠ 0 := by rintro rfl; apply hX0; push_cast at hk; linarith only [hk]
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    rw [← hk, abs_mul, abs_two] at h1
    rw [show (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 by norm_num] at hA1
    linarith only [h1, hA1]
  simp only [ht, ↓reduceIte]
  by_cases h24 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000
  · simp only [h24, ↓reduceIte]
    have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
      by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
      · left; rw [(pc_zero_word hx).2 h0, abs_zero]
      · right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (by omega)
    have h24' : |F32.val x| < 2 ^ 24 := by
      rw [← wordAbs_24]; exact pc_lt_word hx (by norm_num) h24
    obtain ⟨K, hK, -, hrf, hcf, hrv, hcv, -⟩ := pcTan_path m hx hA h24'
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * (|F32.val x| - K) = j := by
      rcases abs_choice (F32.val x) with e | e <;> rw [e]
      · exact ⟨k - 2 * K, by push_cast; linarith only [hk]⟩
      · exact ⟨-k - 2 * K, by push_cast; linarith only [hk]⟩
    have hj2 : |j| ≤ 2 := by
      have : |((j : ℤ) : ℝ)| ≤ 2 := by
        rw [← hj, abs_mul, abs_two]; linarith only [hK]
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have ht2 : |F32.val x| - K = (j : ℝ) / 2 := by linarith only [hj]
    rw [ht2] at hrv hcv
    rcases (show j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 by rw [abs_le] at hj2; omega)
      with e | e | e | e | e <;> rw [e] at hrv hcv <;> norm_num at hrv hcv
    all_goals first
      | rw [ptBranchIn_zero m P hrf hrv, ptBranch_zero m P hrf hrv]
      | rw [ptBranchIn_pole m P hrf hcf (by rw [hrv]; norm_num) hcv,
          ptBranch_pole m P hrf hcf (by rw [hrv]; norm_num) hcv]
  · simp only [h24, hfa, ↓reduceIte]

/-! ## Off the multiples of `1/2` -/

set_option maxHeartbeats 1000000 in
theorem ptInTanF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (hlo : ptExcLo near E = true)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h2 : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    F32.EnclX (ptInTanF m P E x).1 (ptInTanF m P E x).2.1 (Real.tan (Real.pi * F32.val x)) := by
  have hX0 : F32.val x ≠ 0 := fun e => h2 0 (by rw [e]; simp)
  have ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc; exact hX0 ((pc_zero_word hx).2 (by omega))
  have hA0 : 0 < |F32.val x| := abs_pos.2 hX0
  have h2a : ∀ k : ℤ, 2 * |F32.val x| ≠ k := by
    intro k e
    rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
    · exact h2 k e
    · exact h2 (-k) (by push_cast; linarith)
  unfold ptInTanF
  rcases pcExcIn_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptInTanC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  swap
  · rw [he]; exact pt_exc_in h hlo hax m hp (pt_exc_word h.excOK hp hpw)
  rw [he, ptInTanC_eq]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
  · simp only [ha0, ht, and_self, ↓reduceIte]
    exact ptTan_tiny_in hax h.tinyOK m hx ha0 ht
  have h22 : |F32.val x| < 2 ^ 22 := by
    by_contra hc
    obtain ⟨k, hk⟩ := pc_half_of_big hx (not_lt.1 hc)
    exact h2 k hk
  have h22w : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by
    by_contra hc
    have := pc_ge_word hx (by norm_num) (not_lt.1 hc)
    rw [wordAbs_24] at this
    linarith only [this, h22]
  simp only [ht, and_false, h22w, ↓reduceIte]
  have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
    right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (by omega)
  obtain ⟨K, hK, -, hrf, hcf, hrv, hcv, hks, hkc, hsin, hcos, -, hsgx, -⟩ :=
    pcTan_path m hx hA (by linarith only [h22])
  have hrs : val (pcRS m x) = pcRR false (|F32.val x| - K) := by rw [hrv]; simp [pcRR]
  have hrc : val (pcRC m x) = pcRR true (|F32.val x| - K) := by rw [hcv]; simp [pcRR]
  obtain ⟨s0, s1⟩ := pcRR_strict false hK h2a
  obtain ⟨c0, c1⟩ := pcRR_strict true hK h2a
  rw [← hrs] at s0 s1
  rw [← hrc] at c0 c1
  have hT := pt_tan_eq hsin hcos (sgn_cases _) (sgn_cases _)
  rw [← hsgx] at hT
  by_cases hq4 : ∃ k : ℤ, 4 * F32.val x = k
  · -- an odd multiple of `1/4`: `rs = rc = 1/4`
    obtain ⟨k, hk⟩ := hq4
    obtain ⟨j, hj⟩ : ∃ j : ℤ, 4 * |F32.val x| = j := by
      rcases abs_choice (F32.val x) with e | e <;> rw [e]
      · exact ⟨k, hk⟩
      · exact ⟨-k, by push_cast; linarith only [hk]⟩
    have hAK : |F32.val x| - K = ((j - 4 * K : ℤ) : ℝ) / 4 := by push_cast; linarith only [hj]
    have hd4 : |j - 4 * K| ≤ 4 := by
      have h1 := hK
      rw [hAK, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num),
        ← Int.cast_abs] at h1
      exact_mod_cast h1
    have hodd : j % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one j with e | e
      · exact absurd (show 2 * |F32.val x| = ((j / 2 : ℤ) : ℝ) by
          have : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) := by exact_mod_cast (show j = 2 * (j / 2) by omega)
          linarith only [hj, this]) (h2a (j / 2))
      · exact e
    have hq : pcRR false (|F32.val x| - K) = 1 / 4 ∧ pcRR true (|F32.val x| - K) = 1 / 4 := by
      rw [hAK]
      rcases (show j - 4 * K = -3 ∨ j - 4 * K = -1 ∨ j - 4 * K = 1 ∨ j - 4 * K = 3 by
        rw [abs_le] at hd4; omega) with e | e | e | e <;> rw [e] <;> norm_num [pcRR]
    have e1 : val (pcRS m x) = 1 / 4 := hrs.trans hq.1
    have e2 : val (pcRC m x) = 1 / 4 := hrc.trans hq.2
    have hrr : pcRS m x = pcRC m x := pt_eq64 (by rw [e1, e2]) (by rw [e1]; norm_num)
    rw [← hrr, ptBranchIn_quarter m P hrf s0]
    refine pcBoth_one _ ?_
    have hS : Real.sin (Real.pi * (1 / 4)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    rw [hT, e1, e2, div_self hS, mul_one]
  · have h21 : |F32.val x| < 2 ^ 21 := by
      by_contra hc
      exact hq4 (pt_quarter_of_big hx (not_lt.1 hc))
    have hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k := by
      intro k e
      apply hq4
      rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
      · exact ⟨k, by push_cast at e; exact e⟩
      · exact ⟨-k, by push_cast at e ⊢; linarith only [e]⟩
    have hne : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pcRS m x)) ≠
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pcRC m x)) := by
      intro e
      have e1 := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (toNatBits_lt64 _), Nat.mod_eq_of_lt (toNatBits_lt64 _)] at e1
      have e2 : pcRS m x = pcRC m x := by
        have := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary64)) e1
        simpa only [ExecFloat.Binary.ofNatBits_toNatBits] using this
      have e3 : val (pcRS m x) = val (pcRC m x) := by rw [e2]
      rw [hrv, hcv] at e3
      exact hq4 (quarter_of_abs (quarter_of_eq e3))
    rw [ptBranchIn_quot m P hrf hcf s0 c0 hne]
    exact pt_kernel_in h hax m hx hE (by omega) hA0 h21 hq hrf hcf (pc_r52 s0 hks) s1.le
      (pc_r52 c0 hkc) c1.le ⟨K, hK, hrs, hrc⟩ hT

/-- **NaN and the infinities** give NaN at both ends. -/
theorem ptInTanF_nan {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (ptInTanF m P E x).1 = true ∧
      ExecFloat.Binary.isNaN (ptInTanF m P E x).2.1 = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
    fun e => hx ((pc_fin_word x).2 e)
  unfold ptInTanF
  rcases pcExcIn_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptInTanC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, ptInTanC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
    simp only [h1, h2, hfa, ↓reduceIte]
    exact pc_nan_ends
  · exfalso
    have hw := pt_exc_word h.excOK hp hpw
    have he := all_mem h.excOK hp
    simp only [Bool.and_eq_true] at he
    rw [← hw] at he
    exact hx (ptDom_spec he.1).1

/-- **The interval CellPoly `tanpif` keeps the interval promise in every mode.** -/
theorem ptInTanFn_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    {H : Mathri.IR.ExHash} (h : PTOK P c cs N E near) (hlo : ptExcLo near E = true)
    (hok : cpHashOK H E = true)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near)
    (name : String) (m : Mode) : TanPiSpec32In ((ptInTanFn P E H name).runM m) := by
  rw [funext (ptInTanFn_runM m P hok name)]
  refine ⟨fun _ hx h2 => ptInTanF_acc h hlo hax m hx h2, fun x hx n hn => ?_,
    fun x hx n hn => ?_, fun _ hx => ptInTanF_nan h m hx⟩
  · show ExecFloat.Binary.toNatBits (ptInTanF m P E x).1 = _ ∧
      ExecFloat.Binary.toNatBits (ptInTanF m P E x).2.1 = _
    rw [pt_in_both h m hx (k := 2 * n) (by rw [hn]; push_cast; ring)]
    exact ⟨ptTanF_int h m hx hn, ptTanF_int h m hx hn⟩
  · show ExecFloat.Binary.toNatBits (ptInTanF m P E x).1 = _ ∧
      ExecFloat.Binary.toNatBits (ptInTanF m P E x).2.1 = _
    rw [pt_in_both h m hx (k := 2 * n + 1) (by rw [hn]; push_cast; ring)]
    exact ⟨ptTanF_half h m hx hn, ptTanF_half h m hx hn⟩

end Mathri.Pi
