/-
The binary64 `erf` kernel in any rounding mode (`Mathri.Erf.e64KerM` on the words of
`Mathri.Erf.F64.Data`): for a finite `2^-30 ≤ |x| < 95/16`, a pair `(s, l)` with
`|s + l - erf x| ≤ (2^-54 - 2^-60)·|erf x|`, `|l| ≤ |s|/4` and `2^-1000 ≤ |s| ≤ 2^1000`.

* the small path (`|x| < 1/16`): `Mathri.Erf.small64_spec`;
* the cells: the index `i = ⌊16|x|⌋` from the word, `z = |x| - (2i + 1)/32` exact, and the cell's
  check (`Mathri.Erf.ECell64.ok_spec`); the sign of `x` last.
-/
module

public import Mathri.Erf.F64.Cert
public import Mathri.Erf.F64.Fn
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.Erf.F64.LowCert

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM)
open Mathri.Erf.F64.Data (cells words smallS smallN smallP smallM)

set_option exponentiation.threshold 2000

/-- What the kernel promises for `erf v`. -/
def PairOK (v : ℝ) (p : Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - erf v| ≤ e64B * |erf v| ∧
    |val p.2| ≤ |val p.1| / 4 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val p.1| ∧ |val p.1| ≤ 2 ^ (1000 : ℤ)

/-! ## The index of the cell -/

/-- The index from the word `A` of `|x|`, `1/16 ≤ |x| < 8`. -/
theorem e64Idx_toNat {A : ℕ} (h1 : 0x3fb0000000000000 ≤ A) (h2 : A < 0x4020000000000000) :
    (e64Idx (BitVec.ofNat 64 A)).toNat = (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) := by
  have hA : A < 2 ^ 64 := by omega
  have hE : (BitVec.ofNat 64 A >>> 52).toNat = A / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA]
  have hs : (1071#64 - (BitVec.ofNat 64 A >>> 52)).toNat % 64 = 1071 - A / 2 ^ 52 := by
    rw [BitVec.toNat_sub, hE]; simp only [BitVec.toNat_ofNat]; omega
  have hm : ((BitVec.ofNat 64 A &&& 0xfffffffffffff#64) ||| 0x10000000000000#64).toNat =
      A % 2 ^ 52 + 2 ^ 52 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
    exact Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by norm_num))
  unfold e64Idx
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hm, hs, Nat.shiftRight_eq_div_pow]
  have : (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) < 2 ^ 32 := by
    have h1' : 2 ^ 46 ≤ 2 ^ (1071 - A / 2 ^ 52) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : A % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by omega
    calc (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) ≤ (A % 2 ^ 52 + 2 ^ 52) / 2 ^ 46 :=
          Nat.div_le_div_left h1' (by positivity)
      _ < 2 ^ 32 := by omega
  exact Nat.mod_eq_of_lt this

/-- The cell of `|x|`: `i = ⌊16|x|⌋` in `[1, 94]`, and `|x| - (2i + 1)/32` on the grid, at most
`1/32`, and zero or at least `2^-56`. -/
theorem cell_split {A : ℕ} (h1 : 0x3fb0000000000000 ≤ A) (h2 : A < 0x4017c00000000000) :
    1 ≤ (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) ∧
      (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) ≤ 94 ∧
      OnGrid (wordAbs A - (2 * ((A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) : ℕ) + 1) / 32) ∧
      |wordAbs A - (2 * ((A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) : ℕ) + 1) / 32| ≤ 1 / 32 ∧
      (wordAbs A - (2 * ((A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) : ℕ) + 1) / 32 = 0 ∨
        (2 : ℝ) ^ (-400 : ℤ) ≤
          |wordAbs A - (2 * ((A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) : ℕ) + 1) / 32|) := by
  set E := A / 2 ^ 52 with hEd
  set F := A % 2 ^ 52 with hFd
  have hE1 : 1019 ≤ E := by omega
  have hE2 : E ≤ 1025 := by omega
  set s := 1071 - E with hsd
  have hs1 : 1 ≤ s := by omega
  set Ph : ℕ := 2 ^ (s - 1) with hPh
  have hP : 2 ^ s = 2 * Ph := by rw [hPh, ← pow_succ']; congr 1; omega
  have hPh0 : 0 < Ph := by positivity
  set k := (F + 2 ^ 52) / 2 ^ s with hkd
  set r := (F + 2 ^ 52) % 2 ^ s with hrd
  have hdiv : F + 2 ^ 52 = k * (2 * Ph) + r := by rw [← hP]; exact (Nat.div_add_mod' _ _).symm
  have hr : r < 2 * Ph := by rw [← hP]; exact Nat.mod_lt _ (by positivity)
  have hF : F < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  -- the scale
  set u : ℝ := 2 ^ ((E : ℤ) - 1075) with hud
  have hu0 : 0 < u := zpow_pos (by norm_num) _
  have hu32 : (Ph : ℝ) * u = 1 / 32 := by
    rw [hPh, hud]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rw [show ((s - 1 : ℕ) : ℤ) + ((E : ℤ) - 1075) = -5 by omega]; norm_num
  have hwa : wordAbs A = ((F + 2 ^ 52 : ℕ) : ℝ) * u := by
    unfold wordAbs; rw [hud, ← hEd, ← hFd]; push_cast; ring
  have hz : wordAbs A - (2 * (k : ℝ) + 1) / 32 = ((r : ℝ) - Ph) * u := by
    have e : (2 * (k : ℝ) + 1) / 32 = (2 * (k : ℝ) + 1) * (Ph * u) := by rw [hu32]; ring
    rw [hwa, hdiv, e]; push_cast; ring
  -- `k` in `[1, 94]`
  have hk1 : 1 ≤ k := by
    rw [hkd]; apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [one_mul, hsd]
    calc 2 ^ (1071 - E) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ F + 2 ^ 52 := by omega
  have hk94 : k ≤ 94 := by
    rcases (by omega : E ≤ 1024 ∨ E = 1025) with hE | hE
    · have : 2 ^ 47 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : k ≤ (F + 2 ^ 52) / 2 ^ 47 := Nat.div_le_div_left this (by positivity)
      omega
    · have : s = 46 := by omega
      rw [hkd, this]; omega
  refine ⟨hk1, hk94, ?_, ?_, ?_⟩
  · rw [show (2 * ((k : ℕ) : ℝ) + 1) = (2 * (k : ℝ) + 1) from rfl, hz]
    refine ⟨(r : ℤ) - Ph, (E : ℤ) - 1075, by rw [hud]; push_cast; ring, ?_, by omega⟩
    have : Ph ≤ 2 ^ 51 := by rw [hPh]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [abs_lt]; constructor <;> push_cast <;> omega
  · rw [hz, abs_mul, abs_of_pos hu0, ← hu32]
    refine mul_le_mul_of_nonneg_right ?_ hu0.le
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    · have : (r : ℝ) + 1 ≤ 2 * Ph := by exact_mod_cast hr
      linarith
  · rw [hz]
    by_cases h0 : r = Ph
    · left; rw [h0, sub_self, zero_mul]
    · right
      have h1 : (1 : ℝ) ≤ |(r : ℝ) - Ph| := by
        rcases Nat.lt_or_gt_of_ne h0 with h | h
        · have : (r : ℝ) + 1 ≤ Ph := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (Ph : ℝ) + 1 ≤ r := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      rw [abs_mul, abs_of_pos hu0]
      have hu : (2 : ℝ) ^ (-400 : ℤ) ≤ u := by
        rw [hud]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact hu.trans (le_mul_of_one_le_left hu0.le h1)

/-! ## The tables -/

theorem drop_map_eq {T : List (List (BitVec 64))} {ws : List ℕ} {i : BitVec 32} (hT : T.length = 12)
    (hw : ws.length = 12) (h : ∀ j, j < 12 → erfTab (T.getD j []) i = ws.getD j 0) :
    (T.drop 4).map (fun t => erfTab t i) = ws.drop 4 := by
  refine List.ext_getElem (by simp [hT, hw]) fun n h1 h2 => ?_
  simp only [List.length_map, List.length_drop, hT] at h1
  have := h (4 + n) (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 + n < T.length),
    List.getElem?_eq_getElem (by omega : 4 + n < ws.length), Option.getD_some] at this
  simp only [List.getElem_map, List.getElem_drop]
  exact this

private theorem ok_finC {e : ECell64} (h : e.ok = true) : isFinW e.c = true := by
  simp only [ECell64.ok, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- The bound of the cell path's error on the word `A` of `|x|`: the check's `ET` of its cell. -/
def e64CellET (A : ℕ) : ℚ :=
  (cells.getD ((A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) - 1) ⟨0, [], 0, 0, 0⟩).ET

/-- The bound of the kernel's error on `x`, `a = |x|`, `A` the word of `a`: `a·smE` on the small
path, the cell's `ET` on the cells. -/
noncomputable def e64KerET (A : ℕ) (a : ℝ) : ℝ :=
  if A < wSmall64 then a * (smE smallS smallN smallP smallM : ℚ) else (e64CellET A : ℝ)

/-- A bound on the kernel's low part: `a/2^7` on the small path, `2^-11` on the cells. -/
noncomputable def e64KerL (A : ℕ) (a : ℝ) : ℝ := if A < wSmall64 then a / 2 ^ 7 else 1 / 2 ^ 11

/-- A cell path `ce` (on the word `A` of `|x|`, `1/16 ≤ |x| < 95/16`) gives the pair for
`erf |x|`, its low part below `2^-11`. -/
def KerCell (ce : BitVec 64 → Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64} {A : ℕ}, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 = A →
    0x3fb0000000000000 ≤ A → A < 0x4017c00000000000 →
    PairOK |val x| (ce (BitVec.ofNat 64 A)) ∧ |val (ce (BitVec.ofNat 64 A)).2| ≤ 1 / 2 ^ 11 ∧
      abs (val (ce (BitVec.ofNat 64 A)).1 + val (ce (BitVec.ofNat 64 A)).2 - erf |val x|) ≤
        (e64CellET A : ℝ)

/-- A small path `sm` gives the pair for `erf x`, `2^-30 ≤ |x| < 1/16`. -/
def KerSmall (sm : Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| → |val x| < 1 / 16 →
    SmallConcl smallS smallN smallP smallM x (sm x)

/-- **The cells**, for any tail scheme `TL` and head scheme `HD` with the promises `TailSpec` and
`HeadSpec`. -/
theorem e64CellG_spec {W : Binary64 → Prop} {HD : HeadFn} {TL : TailFn} (hTL : TailSpec TL)
    (hHD : HeadSpec W HD) (hHW : ∀ w : ℕ, w < 2 ^ 64 → w % 2 ^ 27 = 0 →
    W (f64w w)) (m : Mode) :
    KerCell (e64CellG HD TL m words) := by
  intro x A hx hA h1 h2
  unfold e64CellET
  obtain ⟨hk1, hk94, hg, hz32, hz0⟩ := cell_split h1 h2
  generalize hkd : (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) = k at hk1 hk94 hg hz32 hz0
  have hidx : e64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 (k - 1 + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [e64Idx_toNat h1 (by omega), BitVec.toNat_ofNat, hkd]; omega
  generalize hed : cells.getD (k - 1) ⟨0, [], 0, 0, 0⟩ = e
  have hmem : k - 1 ∈ List.range 94 := List.mem_range.2 (by omega)
  have hok : e.ok = true := hed ▸ List.all_eq_true.1 F64.Cert.cells_ok _ hmem
  have hLc : e.L ≤ 1 / 2 ^ 11 := of_decide_eq_true (hed ▸ List.all_eq_true.1 F64.LowCert.cells_L _ hmem)
  have hlay := List.all_eq_true.1 F64.Cert.layout _ hmem
  rw [hed, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hlay
  have htab := List.all_eq_true.1 F64.Cert.tables _ hmem
  rw [hed, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htab
  obtain ⟨⟨htw, hTl⟩, hC⟩ := htab
  have htw' : ∀ j, j < 12 → erfTab (words.T.getD j []) (BitVec.ofNat 32 (k - 1 + 1)) = e.ws.getD j 0 :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  have hdrop := drop_map_eq hTl hlay.2 htw'
  -- `|x|` and the center
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by unfold absW; rw [word64_abs_toNat, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (ok_finC hok))
  have hc : (dq e.c : ℝ) = (2 * (k : ℝ) + 1) / 32 := by
    rw [hlay.1]; push_cast
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hc]; refine hz32.trans ?_
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hc]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - (2 * (k : ℝ) + 1) / 32 := by
    rw [vz, va, vc, hc]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    ECell64.ok_specG hTL hHD hHW hok m fz (by rw [hzr]; exact hz32) (by rw [hzr]; exact hz0)
  have hp : e64CellG HD TL m words (BitVec.ofNat 64 A) =
      HD m (f64w (e.w 0)) (f64w (e.w 1)) (f64w (e.w 2)) (sub64M m (d64 A) (f64w e.c))
        (TL m (f64w (e.w 3)) (sub64M m (d64 A) (f64w e.c)) (e.ws.drop 4)) := by
    have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
    unfold e64CellG e64Co ECell64.w
    rw [hidx, hA64]
    dsimp only
    rw [hdrop, hC, htw' 0 (by norm_num), htw' 1 (by norm_num), htw' 2 (by norm_num),
      htw' 3 (by norm_num)]
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = |val x| := by
    rw [hzr, hc, hxa]; ring
  rw [harg] at r3 r8
  rw [hp]
  refine ⟨⟨r1, r2, ?_, r4, r5, r6⟩, r7.trans ?_, r8⟩
  · rw [abs_of_nonneg (erf_nonneg (abs_nonneg _))]; exact r3
  · have : ((e.L : ℚ) : ℝ) ≤ ((1 / 2 ^ 11 : ℚ) : ℝ) := by exact_mod_cast hLc
    push_cast at this; exact this

/-- The cell path on the word `A` of `|x|`, `1/16 ≤ |x| < 95/16`: the pair for `erf |x|`, its low
part below `2^-11`. -/
theorem e64Cell_spec (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fb0000000000000 ≤ A)
    (h2 : A < 0x4017c00000000000) : PairOK |val x| (e64CellM m words (BitVec.ofNat 64 A)) ∧
      |val (e64CellM m words (BitVec.ofNat 64 A)).2| ≤ 1 / 2 ^ 11 ∧
      abs (val (e64CellM m words (BitVec.ofNat 64 A)).1 +
        val (e64CellM m words (BitVec.ofNat 64 A)).2 - erf |val x|) ≤ (e64CellET A : ℝ) :=
  e64CellG_spec tailM_spec hddM_headSpec (fun _ hw h27 => hi27_self hw h27) m hx hA h1 h2

private theorem wa_small : wordAbs wSmall64 = 1 / 16 := by unfold wordAbs wSmall64; norm_num
private theorem wa_tiny : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num

/-! ## The kernel -/

/-- **The kernel** on the small path `sm` and the cells `ce`: its pair, its low part below `2^-11`
and `e64KerL`, its error below `e64KerET`. -/
theorem e64KerG_specLE {sm : Binary64 → Binary64 × Binary64} {ce : BitVec 64 →
    Binary64 × Binary64}
    (hsm : KerSmall sm) (hce : KerCell ce) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairOK (val x) (e64KerG sm ce x) ∧ |val (e64KerG sm ce x).2| ≤ 1 / 2 ^ 11 ∧
      |val (e64KerG sm ce x).2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val (e64KerG sm ce x).1 + val (e64KerG sm ce x).2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| := by
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hAd
  have hax : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hx30 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| := wa_tiny ▸ word_ge hx (by unfold wTiny64; norm_num) h1
  unfold e64KerG e64KerET e64KerL
  rw [hax]
  dsimp only
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  rw [hAn]
  by_cases hs : A < wSmall64
  · -- the small path
    rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
    have hx16 : |val x| < 1 / 16 :=
      wa_small ▸ (word_cmp hx (by unfold wSmall64; norm_num)).1 hs
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsm hx hx30 hx16
    have hL : ((smBr smallS : ℚ) : ℝ) + ((|dq (smallS.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 ≤ 1 / 2 ^ 9 := by
      have h' : ((smBr smallS + |dq (smallS.getD 0 0)| / 2 ^ 26 : ℚ) : ℝ) ≤ ((1 / 2 ^ 9 : ℚ) : ℝ) := by
        exact_mod_cast F64.LowCert.small_L.2
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] at h'
      exact h'
    have h0 : (0 : ℝ) ≤ ((smBr smallS : ℚ) : ℝ) + ((|dq (smallS.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 := by
      have a : (0 : ℝ) ≤ ((smBr smallS : ℚ) : ℝ) := by exact_mod_cast F64.LowCert.small_L.1
      have b : (0 : ℝ) ≤ ((|dq (smallS.getD 0 0)| : ℚ) : ℝ) := by exact_mod_cast abs_nonneg _
      positivity
    refine ⟨⟨s1, s2, s3, s4, s5, s6⟩, s7.trans ?_, s7.trans ?_, s8⟩
    · have := mul_le_mul hx16.le (show 2 * (((|dq (smallS.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 +
        ((smBr smallS : ℚ) : ℝ)) + 1 / 2 ^ 600 ≤ 2 / 2 ^ 9 + 1 / 2 ^ 600 by linarith only [hL])
        (by linarith only [h0]) (by norm_num)
      linarith only [this]
    · have := mul_le_mul_of_nonneg_left (show 2 * (((|dq (smallS.getD 0 0)| : ℚ) : ℝ) / 2 ^ 26 +
        ((smBr smallS : ℚ) : ℝ)) + 1 / 2 ^ 600 ≤ 1 / 2 ^ 7 by linarith only [hL]) (abs_nonneg (val x))
      linarith only [this]
  · -- the cells, `erf |x|` with the sign of `x`
    rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
    have hw := toNatBits_lt64 x
    have h16 : 0x3fb0000000000000 ≤ A := by unfold wSmall64 at hs; omega
    obtain ⟨hc, hcl, hcE⟩ := hce hx hAd.symm h16 h2
    have hpos := le_abs_of_word hx (T := 1019) (by norm_num) (by omega)
    generalize ce (BitVec.ofNat 64 A) = p at hc hcl hcE ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    rw [sp64_bits]
    by_cases hsg : ExecFloat.Binary.toNatBits x < 0x8000000000000000
    · rw [ite_eq_left hsg]
      rw [abs_of_nonneg (hpos.2.1 hsg)] at c3 hcE
      exact ⟨⟨c1, c2, c3, c4, c5, c6⟩, hcl, hcl, hcE⟩
    · rw [ite_eq_right hsg]
      have h0 : val x ≤ 0 := hpos.2.2 (by omega)
      rw [abs_of_nonpos h0, erf_neg, abs_neg] at c3
      rw [abs_of_nonpos h0, erf_neg] at hcE
      refine ⟨⟨neg_fin c1, neg_fin c2, ?_, ?_, ?_, ?_⟩,
        by rw [val_neg c2, abs_neg]; exact hcl, by rw [val_neg c2, abs_neg]; exact hcl, ?_⟩
      · rw [val_neg c1, val_neg c2]
        have e : -val p.1 + -val p.2 - erf (val x) = -(val p.1 + val p.2 - -erf (val x)) := by ring
        rw [e, abs_neg]; exact c3
      · rw [val_neg c1, val_neg c2, abs_neg, abs_neg]; exact c4
      · rw [val_neg c1, abs_neg]; exact c5
      · rw [val_neg c1, abs_neg]; exact c6
      · rw [val_neg c1, val_neg c2]
        have e : -val p.1 + -val p.2 - erf (val x) = -(val p.1 + val p.2 - -erf (val x)) := by ring
        rw [e, abs_neg]; exact hcE

/-- The kernel's pair, its low part below `2^-11` and `e64KerL`, its error below `e64KerET`. -/
theorem e64Ker_specLE (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairOK (val x) (e64KerM m words x) ∧ |val (e64KerM m words x).2| ≤ 1 / 2 ^ 11 ∧
      |val (e64KerM m words x).2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
      |val (e64KerM m words x).1 + val (e64KerM m words x).2 - erf (val x)| ≤
        e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| :=
  e64KerG_specLE (sm := e64SmallM m words) (ce := e64CellM m words)
    (fun hx h0 h1 => small64_spec F64.Cert.small m hx h0 h1)
    (fun hx hA h1 h2 => e64Cell_spec m hx hA h1 h2) hx h1 h2

/-- The kernel's pair, its low part below `2^-11`. -/
theorem e64Ker_specL (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    PairOK (val x) (e64KerM m words x) ∧ |val (e64KerM m words x).2| ≤ 1 / 2 ^ 11 :=
  ⟨(e64Ker_specLE m hx h1 h2).1, (e64Ker_specLE m hx h1 h2).2.1⟩

/-- **The kernel's error** is below `e64KerET`: `|x|·smE` on the small path, the cell's `ET` on
the cells; its low part below `e64KerL` (for the Ziv test of `erf_cr`). -/
theorem e64Ker_specE (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    |val (e64KerM m words x).1 + val (e64KerM m words x).2 - erf (val x)| ≤
      e64KerET (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| ∧
    |val (e64KerM m words x).2| ≤ e64KerL (ExecFloat.Binary.toNatBits x % 2 ^ 63) |val x| :=
  ⟨(e64Ker_specLE m hx h1 h2).2.2.2, (e64Ker_specLE m hx h1 h2).2.2.1⟩

theorem e64Ker_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) : PairOK (val x) (e64KerM m words x) :=
  (e64Ker_specLE m hx h1 h2).1

end Mathri.Erf
