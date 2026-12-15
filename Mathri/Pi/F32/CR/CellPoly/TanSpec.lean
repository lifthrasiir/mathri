/-
**The CellPoly `tanpif` keeps its promise in every rounding mode** (`ptTanF_spec`), under
`Mathri.TMD.tanpif_cell` and the checks of `PTOK`:

* off the multiples of `1/2`: the exceptions (`pt_exc`), the tiny inputs (`ptTan_tiny`), `±1` at
  the odd multiples of `1/4` (`rs = rc = 1/4`: both kernels are one binary64, their quotient 1),
  the quotient of the kernels elsewhere (`pt_kernel`); from `2^21` up every binary32 is a multiple
  of `1/4`, from `2^22` up of `1/2`;
* at the integers: `rs = 0` gives the zero of the sign of `sinpi`'s sign word, `x`'s flipped by
  the parity of `|x|`; from `2^24` up (even integers) the zero of `x`'s sign;
* at the half-integers: `rc = 0` gives the infinity of that sign;
* NaN for NaN and the infinities.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TanKernel
public import Mathri.Pi.F32.CR.CellPoly.TanTiny
public import Mathri.Pi.F32.CR.CellPoly.SinSpec
import Mathri.F32.Ops
import Mathri.F64.ModeDiv
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- What `tanpif` promises in the mode `m`: the rounding of `tan(πx)` in `m` off the multiples of
`1/2`, IEEE's zeros at the integers and infinities at the half-integers (`TanPiSpec32`), NaN for
NaN and the infinities. -/
def TanPiSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → (∀ n : ℤ, 2 * F32.val x ≠ n) →
    F32.IsRound m (Real.tan (Real.pi * F32.val x)) (f x)) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n →
    ExecFloat.Binary.toNatBits (f x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, F32.Fin32 x → ∀ n : ℤ, F32.val x = n + 1 / 2 →
    ExecFloat.Binary.toNatBits (f x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

/-- `tanpif`'s core by the word `a` of `|x|`. -/
theorem ptTanC_eq (m : Mode) (P : PCPoly) (x : Binary32) :
    ptTanC m P x =
      if 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff then
        rndM m (mul64M m (extM m x) (f64w wPCPi))
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 then
        ptBranch m P (pcRS m x) (pcRC m x)
          (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) (pcSgC m x)
      else if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
        ptSpecial false (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31)
      else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat := by
  unfold ptTanC
  simp only [show (0x30ffffff#32).toNat = 0x30ffffff from rfl,
    pc_tiny_word x 0x30ffffff (by norm_num), pc_ax, show (0x4b800000#32).toNat = 0x4b800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl]

theorem ptBranch_quot (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs) (hcf : Fin64 rc)
    (hs : 0 < val rs) (hc : 0 < val rc) (sgS sgC : BitVec 32) :
    ptBranch m P rs rc sgS sgC = rndM m (pcSigned (sgS ^^^ sgC) (ptQuot m P rs rc)) := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranch
  simp only [lt_iff z0f hsf, lt_iff z0f hcf, z0v, hs, hc, ↓reduceIte]

theorem ptBranch_zero (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs)
    (hs : val rs = 0) (sgS sgC : BitVec 32) :
    ptBranch m P rs rc sgS sgC = ptSpecial false sgS := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranch
  simp only [lt_iff z0f hsf, z0v, hs, lt_irrefl, ↓reduceIte]

theorem ptBranch_pole (m : Mode) (P : PCPoly) {rs rc : Binary64} (hsf : Fin64 rs) (hcf : Fin64 rc)
    (hs : 0 < val rs) (hc : val rc = 0) (sgS sgC : BitVec 32) :
    ptBranch m P rs rc sgS sgC = ptSpecial true sgS := by
  obtain ⟨⟨z0f, z0v⟩, -⟩ := pc_zero_half
  unfold ptBranch
  simp only [lt_iff z0f hsf, lt_iff z0f hcf, z0v, hs, hc, lt_irrefl, ↓reduceIte]

theorem ptSpecial_bits (b : ℕ) (hb : b < 2) :
    ExecFloat.Binary.toNatBits (ptSpecial false (BitVec.ofNat 32 b)) = b * 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits (ptSpecial true (BitVec.ofNat 32 b)) = 0x7f800000 + b * 2 ^ 31 := by
  interval_cases b <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- The sign word of `x` by its word. -/
theorem pt_xsign (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x / 2 ^ 31) := by
  have hw := F32.bits32_lt x
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]

/-- The word of an exception is that of `x`. -/
theorem pt_exc_word {near E : List (ℕ × ℕ)} (h : ptExcOK near E = true)
    {p : ℕ × ℕ} (hp : p ∈ E) {x : Binary32}
    (hw : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 p.1) :
    ExecFloat.Binary.toNatBits x = p.1 := by
  have he := all_mem h hp
  simp only [ptDom, Bool.and_eq_true, decide_eq_true_eq] at he
  have h1 : p.1 < 2 ^ 32 := he.1.1.1.1
  have := congrArg BitVec.toNat hw
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt x),
    Nat.mod_eq_of_lt h1] at this

/-- An exception's `x` is no multiple of `1/4`. -/
theorem pt_exc_q {near E : List (ℕ × ℕ)} (h : ptExcOK near E = true) {p : ℕ × ℕ} (hp : p ∈ E)
    {x : Binary32} (hw : ExecFloat.Binary.toNatBits x = p.1) : ∀ k : ℤ, 4 * F32.val x ≠ k := by
  have he := all_mem h hp
  simp only [Bool.and_eq_true] at he
  rw [← hw] at he
  exact (ptDom_spec he.1).2.2.2

private theorem sgn_cases (sg : BitVec 32) : pcSgn sg = 1 ∨ pcSgn sg = -1 := by
  unfold pcSgn; split_ifs <;> simp

private theorem wordAbs_21 : F32.wordAbs32 0x4a000000 = 2 ^ 21 := by
  norm_num [F32.wordAbs32]

/-- From `2^21` up a binary32 is a multiple of `1/4`. -/
theorem pt_quarter_of_big {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 21 ≤ |F32.val x|) :
    ∃ k : ℤ, 4 * F32.val x = k := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 21 (by
    rw [show (2 : ℝ) ^ (21 : ℤ) = 2 ^ 21 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- A binary32 value of magnitude at least `2^24` is an even integer. -/
theorem pt_big_even {x : Binary32} (hx : F32.Fin32 x) (h : 2 ^ 24 ≤ |F32.val x|) :
    ∃ m : ℤ, F32.val x = 2 * m := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by
    rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num; ring⟩

/-- `tan(πx)` from the two reductions. -/
theorem pt_tan_eq {X S C sS sC : ℝ} (hs : Real.sin X = sS * S) (hc : Real.cos X = sC * C)
    (hsS : sS = 1 ∨ sS = -1) (hsC : sC = 1 ∨ sC = -1) :
    Real.tan X = sS * sC * (S / C) := by
  rw [Real.tan_eq_sin_div_cos, hs, hc]
  rcases hsS with e | e <;> rcases hsC with e' | e' <;> rw [e, e'] <;> ring

/-- Two finite binary64 of one nonzero value are one. -/
theorem pt_eq64 {a b : Binary64} (h : val a = val b) (h0 : val a ≠ 0) : a = b := by
  apply Configured.Family.toModel_injective
  exact Model.eq_of_toReal_eq_of_nonzero h h0

set_option maxHeartbeats 1000000 in
/-- **At an odd multiple of `1/4`**: `±1` exactly. -/
theorem pt_quarter {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {rs rc : Binary64} (hsf : Fin64 rs)
    (hs : val rs = 1 / 4) (hc : val rc = 1 / 4) {sg : BitVec 32} {v : ℝ}
    (hv : v = pcSgn sg * (Real.sin (Real.pi * val rs) / Real.sin (Real.pi * val rc))) :
    F32.IsRound m v (rndM m (pcSigned sg (ptQuot m P rs rc))) := by
  have hrr : rs = rc := pt_eq64 (by rw [hs, hc]) (by rw [hs]; norm_num)
  subst hrr
  have hS : 0 < Real.sin (Real.pi * val rs) :=
    Real.sin_pos_of_pos_of_lt_pi (by rw [hs]; positivity) (by rw [hs]; nlinarith [Real.pi_pos])
  rw [div_self hS.ne', mul_one] at hv
  obtain ⟨kf, -, kss⟩ := pcKer_rel m h.ker hsf (by rw [hs]; norm_num) (by rw [hs]; norm_num)
  unfold ptQuot
  generalize pcKer m (f64w P.c) (P.cs.map f64w) rs = k at kf kss ⊢
  have hk0 : 0 < val k := by
    obtain ⟨a1, -⟩ := abs_le.1 kss
    linarith only [a1, hS]
  have hb : |val k / val k| ≤ 2 ^ (1023 : ℤ) := by
    rw [div_self hk0.ne', abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨qf, qv⟩ := divM_spec m kf kf hk0.ne' hb
  rw [div_self hk0.ne'] at qv
  have g1 : OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  rw [roundAtM_of_onGrid m g1] at qv
  generalize ExecFloat.Binary.div k k m = q at qf qv ⊢
  obtain ⟨af, av⟩ := pcSigned_spec sg qf
  have av' : val (pcSigned sg q) = pcSgn sg := by
    have : val (pcSigned sg q) = pcSgn sg * val q := av
    rw [this, qv, mul_one]
  have hM : (1 : ℝ) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num
  rcases sgn_cases sg with e | e <;> rw [e] at av' hv
  · exact rndM_isRound m af (by rw [av']; norm_num) (by rw [av']; exact hM) (by rw [hv]; norm_num)
      (by rw [av', hv])
  · exact rndM_isRound_neg m af (by rw [av']; norm_num) (by rw [av']; linarith only [hM])
      (by rw [hv]; norm_num) (by rw [av', hv])

set_option maxHeartbeats 1000000 in
/-- **Off the multiples of `1/2`.** -/
theorem ptTanF_acc {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h2 : ∀ n : ℤ, 2 * F32.val x ≠ n) :
    F32.IsRound m (Real.tan (Real.pi * F32.val x)) (ptTanF m P E x) := by
  have hX0 : F32.val x ≠ 0 := fun e => h2 0 (by rw [e]; simp)
  have ha0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc; exact hX0 ((pc_zero_word hx).2 (by omega))
  have hA0 : 0 < |F32.val x| := abs_pos.2 hX0
  have h2a : ∀ k : ℤ, 2 * |F32.val x| ≠ k := by
    intro k e
    rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
    · exact h2 k e
    · exact h2 (-k) (by push_cast; linarith)
  unfold ptTanF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x) with
    ⟨he, hE⟩ | ⟨p, hp, hpw, he⟩
  swap
  · rw [he]; exact pt_exc h hax m hp (pt_exc_word h.excOK hp hpw)
  rw [he, ptTanC_eq]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
  · simp only [ha0, ht, and_self, ↓reduceIte]
    exact ptTan_tiny hax h.tinyOK m hx ha0 ht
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
  rw [ptBranch_quot m P hrf hcf s0 c0]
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
    exact pt_quarter h m hrf (hrs.trans hq.1) (hrc.trans hq.2) hT
  · have h21 : |F32.val x| < 2 ^ 21 := by
      by_contra hc
      exact hq4 (pt_quarter_of_big hx (not_lt.1 hc))
    have hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k := by
      intro k e
      apply hq4
      rcases abs_choice (F32.val x) with e' | e' <;> rw [e'] at e
      · exact ⟨k, by push_cast at e; exact e⟩
      · exact ⟨-k, by push_cast at e ⊢; linarith only [e]⟩
    exact pt_kernel h hax m hx hE (by omega) hA0 h21 hq hrf hcf (pc_r52 s0 hks) s1.le (pc_r52 c0 hkc) c1.le
      ⟨K, hK, hrs, hrc⟩ hT

set_option maxHeartbeats 1000000 in
/-- **At the integers**: IEEE's zero, of `x`'s sign flipped for an odd `|x|`. -/
theorem ptTanF_int {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n) :
    ExecFloat.Binary.toNatBits (ptTanF m P E x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + n.natAbs) % 2 * 2 ^ 31 := by
  have hs01 : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by have := F32.bits32_lt x; omega
  have hfa : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := (pc_fin_word x).1 hx
  have hA' : |F32.val x| = ((n.natAbs : ℤ) : ℝ) := by rw [hn, Int.natCast_natAbs, Int.cast_abs]
  unfold ptTanF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  swap
  · exact absurd (by rw [hn]; push_cast; ring)
      (pt_exc_q h.excOK hp (pt_exc_word h.excOK hp hpw) (4 * n))
  rw [he, ptTanC_eq]
  by_cases ht : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff
  · exfalso
    have hX0 : F32.val x ≠ 0 := fun e => by rw [(pc_zero_word hx).1 e] at ht; omega
    have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
      rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hX0 hn
    have : (1 : ℝ) ≤ |F32.val x| := by
      rw [hn, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have : (2 : ℝ) ^ (-29 : ℤ) < 1 := by norm_num
    linarith
  simp only [ht, ↓reduceIte]
  by_cases h24 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000
  · simp only [h24, ↓reduceIte]
    have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
      by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
      · left; rw [(pc_zero_word hx).2 h0, abs_zero]
      · right; rw [← wordAbs_29]; exact pc_ge_word hx (by norm_num) (by omega)
    have h24' : |F32.val x| < 2 ^ 24 := by
      rw [← wordAbs_24]; exact pc_lt_word hx (by norm_num) h24
    obtain ⟨K, hK, hlt, hrf, -, hrv, -, -, -, -, -, -, -, hSb⟩ := pcTan_path m hx hA h24'
    have hr0 : val (pcRS m x) = 0 := by
      rw [hrv]
      have := (pcRR_int hK hA').1
      simpa [pcRR] using this
    rw [ptBranch_zero m P hrf hr0, hSb, (ptSpecial_bits _ (Nat.mod_lt _ (by norm_num))).1]
    have e : |F32.val x| - K = (((n.natAbs : ℤ) - K : ℤ) : ℝ) := by rw [hA']; push_cast; ring
    rw [e] at hK hlt ⊢
    have a1 : |(n.natAbs : ℤ) - K| ≤ 1 := by rw [← Int.cast_abs] at hK; exact_mod_cast hK
    have a2 : (n.natAbs : ℤ) - K < 1 := by exact_mod_cast hlt
    rw [abs_le] at a1
    rcases (show (n.natAbs : ℤ) - K = 0 ∨ (n.natAbs : ℤ) - K = -1 by omega) with d | d <;>
      rw [d] <;> norm_num <;> omega
  · simp only [h24, hfa, ↓reduceIte]
    rw [pt_xsign, (ptSpecial_bits _ hs01).1]
    have h24' : 2 ^ 24 ≤ |F32.val x| := by
      rw [← wordAbs_24]; exact pc_ge_word hx (by norm_num) (by omega)
    obtain ⟨k, hk⟩ := pt_big_even hx h24'
    have hnk : n = 2 * k := by
      have : ((n : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega

set_option maxHeartbeats 1000000 in
/-- **At the half-integers**: IEEE's infinity, `+∞` at `n + 1/2` for an even `n`. -/
theorem ptTanF_half {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = n + 1 / 2) :
    ExecFloat.Binary.toNatBits (ptTanF m P E x) = 0x7f800000 + n.natAbs % 2 * 2 ^ 31 := by
  have hw := F32.bits32_lt x
  obtain ⟨sp, sn, -, -⟩ := F32.val_word_sign x hx
  set j : ℤ := if 0 ≤ n then n else -n - 1 with hj
  have hAj : |F32.val x| = j + 1 / 2 := by
    rw [hn, hj]
    split_ifs with h0
    · rw [abs_of_nonneg (by have : (0 : ℝ) ≤ n := by exact_mod_cast h0
                            linarith)]
    · rw [abs_of_neg (by have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
                         linarith)]
      push_cast; ring
  have hsx : ExecFloat.Binary.toNatBits x / 2 ^ 31 = if 0 ≤ n then 0 else 1 := by
    split_ifs with h0
    · have : (0 : ℝ) < F32.val x := by
        rw [hn]; have : (0 : ℝ) ≤ n := by exact_mod_cast h0
        linarith
      by_contra hc
      have := sn (by omega)
      linarith
    · have : F32.val x < 0 := by
        rw [hn]; have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith
      by_contra hc
      have := sp (by omega)
      linarith
  unfold ptTanF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  swap
  · exact absurd (by rw [hn]; push_cast; ring)
      (pt_exc_q h.excOK hp (pt_exc_word h.excOK hp hpw) (4 * n + 2))
  rw [he, ptTanC_eq]
  have hj0 : (0 : ℝ) ≤ j := by
    have : (0 : ℤ) ≤ j := by rw [hj]; split_ifs <;> omega
    exact_mod_cast this
  have hA12 : (1 / 2 : ℝ) ≤ |F32.val x| := by rw [hAj]; linarith
  have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff := by
    intro ht
    have hA1 : |F32.val x| < 2 ^ (-29 : ℤ) := by
      rw [← wordAbs_29]; exact pc_lt_word hx (by norm_num) (by omega)
    have : (2 : ℝ) ^ (-29 : ℤ) < 1 / 2 := by norm_num
    exact absurd (hA12.trans_lt hA1) (not_lt.2 this.le)
  have h23 : |F32.val x| < 2 ^ 23 := by
    by_contra hc
    obtain ⟨k, hk⟩ := pc_int_of_big hx (not_lt.1 hc)
    have : ((k - n : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have h1 : (0 : ℤ) < k - n := by exact_mod_cast (show (0 : ℝ) < ((k - n : ℤ) : ℝ) by linarith)
    have h2 : k - n < (1 : ℤ) := by exact_mod_cast (show ((k - n : ℤ) : ℝ) < 1 by linarith)
    omega
  have h24 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by
    by_contra hc
    have := pc_ge_word hx (by norm_num) (not_lt.1 hc)
    rw [wordAbs_24] at this
    linarith
  simp only [ht, and_false, h24, ↓reduceIte]
  have hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x| := by
    right; have : (2 : ℝ) ^ (-29 : ℤ) < 1 / 2 := by norm_num
    exact this.le.trans hA12
  obtain ⟨K, hK, -, hrf, hcf, hrv, hcv, -, -, -, -, -, -, hSb⟩ :=
    pcTan_path m hx hA (by linarith)
  obtain ⟨q1, q2⟩ := pcRR_half hK hAj
  have hrs : val (pcRS m x) = 1 / 2 := by rw [hrv]; simpa [pcRR] using q1
  have hrc : val (pcRC m x) = 0 := by rw [hcv]; simpa [pcRR] using q2
  rw [ptBranch_pole m P hrf hcf (by rw [hrs]; norm_num) hrc, hSb,
    (ptSpecial_bits _ (Nat.mod_lt _ (by norm_num))).2, hsx]
  have e : |F32.val x| - K = ((j - K : ℤ) : ℝ) + 1 / 2 := by rw [hAj]; push_cast; ring
  rw [e] at hK ⊢
  obtain ⟨l1, l2⟩ := abs_le.1 hK
  have j1 : j - K < 1 := by
    have : ((j - K : ℤ) : ℝ) < 1 := by linarith
    exact_mod_cast this
  have j2 : -2 < j - K := by
    have : (-2 : ℝ) < ((j - K : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  rcases (show j - K = 0 ∨ j - K = -1 by omega) with d | d <;> rw [d] <;> norm_num <;>
    rw [hj] at d <;> split_ifs at d ⊢ <;> omega

/-- **NaN and the infinities** give NaN. -/
theorem ptTanF_nan {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near) (m : Mode) {x : Binary32} (hx : ¬ F32.Fin32 x) :
    ExecFloat.Binary.isNaN (ptTanF m P E x) = true := by
  have hfa : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
    fun e => hx ((pc_fin_word x).2 e)
  unfold ptTanF
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (ptTanC m P x) with
    ⟨he, -⟩ | ⟨p, hp, hpw, -⟩
  · rw [he, ptTanC_eq]
    have h1 : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x30ffffff) := by omega
    have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b800000 := by omega
    simp only [h1, h2, hfa, ↓reduceIte]
    decide +kernel
  · exfalso
    have hw := pt_exc_word h.excOK hp hpw
    have he := all_mem h.excOK hp
    simp only [Bool.and_eq_true] at he
    rw [← hw] at he
    exact hx (ptDom_spec he.1).1

/-- **The CellPoly `tanpif` keeps its promise in every mode.** -/
theorem ptTanF_spec {P : PCPoly} {c : ℚ} {cs : List ℚ} {N : ℕ} {E near : List (ℕ × ℕ)}
    (h : PTOK P c cs N E near)
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near) (m : Mode) :
    TanPiSpec32RM m (ptTanF m P E) :=
  ⟨fun _ hx h2 => ptTanF_acc h hax m hx h2, fun _ hx _ hn => ptTanF_int h m hx hn,
    fun _ hx _ hn => ptTanF_half h m hx hn, fun _ hx => ptTanF_nan h m hx⟩

end Mathri.Pi
