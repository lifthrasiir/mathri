/-
The fast path of the binary64 `erfc_cr` on `7/16 ≤ x < 26.5` (`Mathri.Erfc.cfBigM`):

    xh = hi(x), xl = x - xh, Xh = xh·xh, Xl = (xh + xh)·xl + xl·xl,  sh = Xh·INV + SH, kf = sh - SH
    n = word(sh) - word(SH),  j = n mod 256,  K = n / 256
    t1 = kf·L1 - Xh (exact), a = kf·L2 - Xl,  wl = a + q(t1 + a)      1 + t1 + wl ≈ e^ζ, ζ = n·log 2/256 - x²
    Ph + Pl = erfcx x, the cell `(ax >> 48) - 0x3fdc` of degree 12, renormalized (`cfNorm`)
    S + L = (th + tl)·(Ph + Pl),  H + Lo = (S + L)·(1 + t1 + wl)

`H + Lo` is within `(ET_i/lo_i + 2^-62)·V` of `V = 2^K·erfc x`, `ET_i/lo_i` the relative error of
the cell `i` (`cfBigM_spec`).
-/
module

public import Mathri.Erfc.F64.CR.FastComb
public import Mathri.Erfc.F64.CR.FastRed
public import Mathri.Erfc.F64.CR.FastCert
public import Mathri.Real.Erfcx
public import Mathri.Erf.F64.CR.Ziv
import Mathri.Erfc.F64.Big
import Mathri.Erfc.F64.Fin
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.Erfc.F64.Cell
import Mathri.Erfc.F64.Sq
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (dq isFinW erfTab tailM decodes_dq hi27_self zivLb zivUb ziv_spec)
open Mathri.Erfc.F64.CR.FastData (cells words zE)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The fast path's `(n, H, Lo)`: `erfc x ≈ 2^-(n/256)·(H + Lo)`. -/
noncomputable def cfBigM (m : Mode) (W : C64Words) (x : Binary64) (ax : BitVec 64) :
    BitVec 64 × Binary64 × Binary64 :=
  let n := bits64 (c64Sh m (c64Sq m x).1) &&& 0x7ffffffffffff#64
  let t1 := cfT1 m x
  let wl := cfWl m t1 (cfA m x)
  let th := f64w (erfTab W.H (c64J n))
  let tl := f64w (erfTab W.L (c64J n))
  let P := c64CellM m W ax
  let Q := cfNorm m P.1 P.2
  let SL := c64Comb m th tl Q.1 Q.2
  (n, cfMul m SL.1 SL.2 t1 wl)

/-- `26.5` as a word magnitude: the end of the fast path. -/
def wFast : Nat := 0x403a800000000000

/-! ## The error on reals -/

theorem big_real2 {T E P ET lo X Y Ph Pl Q1 S L G H Lo : ℝ}
    (hT1 : 1 / 2 ≤ T) (hE1 : 997 / 1000 ≤ E)
    (hlo : 1 / 2 ^ 8 ≤ lo) (hP : lo ≤ P) (hET0 : 0 ≤ ET) (hETl : ET ≤ lo / 2 ^ 40)
    (hX : |X - T| ≤ T / 2 ^ 76) (hPP : |Ph + Pl - P| ≤ ET) (hY : |Y - (Ph + Pl)| ≤ (Ph + Pl) / 2 ^ 100)
    (hQ : Q1 ≤ 2 * Y) (hSL : |S + L - X * Y| ≤ Q1 / 2 ^ 75) (hL : |L| ≤ Q1 / 2 ^ 25)
    (hG : |G - E| ≤ 1 / 2 ^ 63) (hHL : |H + Lo - (S + L) * G| ≤ S / 2 ^ 65) :
    |H + Lo - T * E * P| ≤ (ET / lo + 1 / 2 ^ 62) * (T * E * P) := by
  have lo0 : 0 < lo := lt_of_lt_of_le (by norm_num) hlo
  have P0 : 0 < P := lt_of_lt_of_le lo0 hP
  have T0 : 0 < T := lt_of_lt_of_le (by norm_num) hT1
  have E0 : 0 < E := lt_of_lt_of_le (by norm_num) hE1
  set r := ET / lo with hr
  have r0 : 0 ≤ r := div_nonneg hET0 lo0.le
  have r40 : r ≤ 1 / 2 ^ 40 := by
    rw [hr, div_le_iff₀ lo0]; linarith only [hETl]
  have hETr : ET ≤ r * P := by
    have e : ET = r * lo := by rw [hr]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hP r0
  -- `Y` against `P`
  have hPl1 : Ph + Pl ≤ P + ET := by linarith only [(abs_le.1 hPP).2]
  have rP : r * P ≤ P / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right r40 P0.le; linarith only [this]
  have hβ : |Y - P| ≤ r * P + P / 2 ^ 99 := by
    have a := abs_sub_le Y (Ph + Pl) P
    linarith only [a, hY, hPP, hPl1, hETr, rP, P0]
  have hYb : Y ≤ 2 * P := by linarith only [(abs_le.1 hβ).2, rP, P0]
  -- `X·Y` against `T·P`
  have hXb : |X| ≤ T * (1 + 1 / 2 ^ 76) := by
    have := abs_sub_abs_le_abs_sub X T; rw [abs_of_pos T0] at this; linarith only [this, hX]
  have k1 : X * Y - T * P = X * (Y - P) + (X - T) * P := by ring
  have m1 : |X * (Y - P)| ≤ T * (1 + 1 / 2 ^ 76) * (r * P + P / 2 ^ 99) := by
    rw [abs_mul]; exact mul_le_mul hXb hβ (abs_nonneg _) (by positivity)
  have m2 : |(X - T) * P| ≤ T / 2 ^ 76 * P := by
    rw [abs_mul, abs_of_pos P0]; exact mul_le_mul_of_nonneg_right hX P0.le
  have rTP : r * (T * P) ≤ T * P / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right r40 (mul_pos T0 P0).le; linarith only [this]
  have hXY : |X * Y - T * P| ≤ r * (T * P) + T * P / 2 ^ 75 := by
    rw [k1]
    have a := abs_add_le (X * (Y - P)) ((X - T) * P)
    have TP0 := (mul_pos T0 P0).le
    linarith only [a, m1, m2, rTP, TP0]
  -- `S + L`
  have hQ1 : Q1 / 2 ^ 75 ≤ T * P / 2 ^ 72 := by
    have : P ≤ 2 * (T * P) := by have := mul_le_mul_of_nonneg_right hT1 P0.le; linarith only [this]
    linarith only [hQ, hYb, this]
  have hSLb : |S + L - T * P| ≤ r * (T * P) + T * P / 2 ^ 71 := by
    have a := abs_sub_le (S + L) (X * Y) (T * P)
    linarith only [a, hSL, hXY, hQ1, (mul_pos T0 P0).le]
  have hSLv : |S + L| ≤ T * P * (1 + 1 / 2 ^ 39) := by
    have := abs_sub_abs_le_abs_sub (S + L) (T * P)
    rw [abs_of_pos (mul_pos T0 P0)] at this; linarith only [this, hSLb, rTP, (mul_pos T0 P0).le]
  have hSb : S ≤ T * P * (1 + 1 / 2 ^ 20) := by
    have : P ≤ 2 * (T * P) := by have := mul_le_mul_of_nonneg_right hT1 P0.le; linarith only [this]
    have h1 := (abs_le.1 hL).1
    linarith only [(abs_le.1 hSLv).2, h1, hQ, hYb, this, (mul_pos T0 P0).le]
  -- the product
  have k2 : (S + L) * G - T * E * P = (S + L) * (G - E) + E * (S + L - T * P) := by ring
  have m3 : |(S + L) * (G - E)| ≤ T * P * (1 + 1 / 2 ^ 39) * (1 / 2 ^ 63) := by
    rw [abs_mul]; exact mul_le_mul hSLv hG (abs_nonneg _) (by positivity)
  have m4 : |E * (S + L - T * P)| ≤ E * (r * (T * P) + T * P / 2 ^ 71) := by
    rw [abs_mul, abs_of_pos E0]; exact mul_le_mul_of_nonneg_left hSLb E0.le
  have hTP : T * P * (1 / 2 ^ 63 * (5 / 4)) ≤ E * (T * P) * (1 / 2 ^ 62 - 1 / 2 ^ 70) := by
    have := mul_le_mul_of_nonneg_left hE1 (mul_pos T0 P0).le
    nlinarith only [this, (mul_pos T0 P0).le]
  have a := abs_sub_le (H + Lo) ((S + L) * G) (T * E * P)
  rw [k2] at a
  have a2 := abs_add_le ((S + L) * (G - E)) (E * (S + L - T * P))
  have e3 : (ET / lo + 1 / 2 ^ 62) * (T * E * P) = r * (E * (T * P)) + E * (T * P) / 2 ^ 62 := by
    rw [hr]; ring
  rw [e3]
  have TP0 := (mul_pos T0 P0).le
  have hS0 : S / 2 ^ 65 ≤ T * P * (1 + 1 / 2 ^ 20) / 2 ^ 65 := by linarith only [hSb]
  linarith only [a, a2, m3, m4, hHL, hS0, hTP, TP0]

/-! ## The cells -/

theorem drop_map_eq15 {T : List (List (BitVec 64))} {ws : List ℕ} {i : BitVec 32}
    (hT : T.length = 15) (hw : ws.length = 15) (h : ∀ j, j < 15 → erfTab (T.getD j []) i = ws.getD j 0) :
    (T.drop 4).map (fun t => erfTab t i) = ws.drop 4 := by
  refine List.ext_getElem (by simp [hT, hw]) fun n h1 h2 => ?_
  simp only [List.length_map, List.length_drop, hT] at h1
  have := h (4 + n) (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 4 + n < T.length),
    List.getElem?_eq_getElem (by omega : 4 + n < ws.length), Option.getD_some] at this
  simp only [List.getElem_map, List.getElem_drop]
  exact this

theorem okF_finC {e : XCell64} (h : e.okF = true) : isFinW e.c = true := by
  simp only [XCell64.okF, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- **The cell path** of the fast path on the word `A` of `|x|`, `7/16 ≤ |x| < 27.25`: the cell
`e`, its bound `ET` and its Ziv word. -/
theorem cfCell_spec (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A)
    (h2 : A < 0x403b400000000000) :
    let e := cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩
    let P := c64CellM m words (BitVec.ofNat 64 A)
    Fin64 P.1 ∧ Fin64 P.2 ∧ |val P.1 + val P.2 - erfcx (|val x|)| ≤ e.ET ∧
      (e.lo : ℝ) ≤ erfcx (|val x|) ∧ |val P.2| ≤ val P.1 / 512 ∧ 1 / 2 ^ 8 ≤ val P.1 ∧
      val P.1 ≤ 1 ∧ val P.1 + val P.2 ≤ 1 ∧ cfZivOK e (erfTab zE (c64Idx (BitVec.ofNat 64 A))) = true := by
  intro e P
  obtain ⟨hk, hg, hzR, hz0⟩ := xcell_split h1 h2
  have hidx : c64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 (A / 2 ^ 48 - 0x3fdc) := by
    apply BitVec.eq_of_toNat_eq
    rw [c64Idx_toNat h1 (by omega), BitVec.toNat_ofNat]; omega
  set k := A / 2 ^ 48 - 0x3fdc with hkd
  have hed : cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e := rfl
  clear_value e
  have hmem : k ∈ List.range 96 := List.mem_range.2 hk
  have hok : e.okF = true := hed ▸ List.all_eq_true.1 F64.CR.FastCert.cells_ok _ hmem
  have hp : e.tay = true := hed ▸ F64.CR.FastCert.tays k hk
  have hz := List.all_eq_true.1 F64.CR.FastCert.ziv _ hmem
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at hz
  have hlay := List.all_eq_true.1 F64.CR.FastCert.layout _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlay
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at hlay
  obtain ⟨⟨hcq, hRq⟩, hlen⟩ := hlay
  have htab := List.all_eq_true.1 F64.CR.FastCert.tables _ hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  rw [show cells.getD k ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e from hed] at htab
  obtain ⟨⟨htw, hTl⟩, hC⟩ := htab
  have htw' : ∀ j, j < 15 → erfTab (words.T.getD j []) (BitVec.ofNat 32 k) = e.ws.getD j 0 :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  have hdrop := drop_map_eq15 hTl hlen htw'
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by rw [sp64_absW, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (okF_finC hok))
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hcq]; refine hzR.trans ?_
    have hR1 : (xRadius k : ℝ) ≤ 1 := by
      unfold xRadius
      have hp : (2 : ℚ) ^ ((0x3fdc + k) / 16) ≤ 2 ^ 1028 := pow_le_pow_right₀ (by norm_num) (by omega)
      have hq : (2 : ℚ) ^ ((0x3fdc + k) / 16) / 2 ^ 1028 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hp
      exact_mod_cast hq
    have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    exact hR1.trans h1023
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hcq]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - xCenter k := by
    rw [vz, va, vc, hcq]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := XCell64.okF_spec hok hp m fz
    (by rw [hzr, hRq]; exact hzR) (by rw [hzr]; exact hz0)
  have hpe : c64CellM m words (BitVec.ofNat 64 A) = xPair m e (sub64M m (d64 A) (f64w e.c)) := by
    have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
    unfold c64CellM c64Co xPair tailM XCell64.w
    rw [hidx, hA64]
    dsimp only
    rw [hdrop, hC, htw' 0 (by norm_num), htw' 1 (by norm_num), htw' 2 (by norm_num),
      htw' 3 (by norm_num)]
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = |val x| := by
    rw [hzr, hcq, hxa]; ring
  rw [harg] at r3 r4
  have hP : P = xPair m e (sub64M m (d64 A) (f64w e.c)) := hpe
  rw [hP, hidx]
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, hz⟩

/-! ## The fast path -/

/-- `2^(-j/256)` against `2^-K` and `e^(n·log 2/256)`. -/
theorem scale_id2 (x P : ℝ) (N : ℕ) :
    (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) * Real.exp (N * Real.log 2 / 256 - x ^ 2) * P *
      2 ^ (-((N / 256 : ℕ) : ℤ)) = Real.exp (-x ^ 2) * P := by
  have hN : (N : ℝ) = 256 * ((N / 256 : ℕ) : ℝ) + ((N % 256 : ℕ) : ℝ) := by
    have := Nat.div_add_mod N 256; exact_mod_cast this.symm
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
  have e : Real.exp (Real.log 2 * (-((N % 256 : ℕ) : ℝ) / 256)) *
      Real.exp (N * Real.log 2 / 256 - x ^ 2) * P * Real.exp (Real.log 2 * ((-((N / 256 : ℕ) : ℤ) : ℤ) : ℝ)) =
      Real.exp (Real.log 2 * (-((N % 256 : ℕ) : ℝ) / 256) + (N * Real.log 2 / 256 - x ^ 2) +
        Real.log 2 * ((-((N / 256 : ℕ) : ℤ) : ℤ) : ℝ)) * P := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [e]; congr 2
  rw [hN]; simp only [Int.cast_neg, Int.cast_natCast]; ring

theorem k_le2 {K : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 53 / 2)
    (hK : (K : ℝ) * Real.log 2 ≤ x ^ 2 + 3 / 1000) : K ≤ 1013 := by
  have hl := Real.log_two_gt_d9
  have hxx : x ^ 2 ≤ (53 / 2) ^ 2 := pow_le_pow_left₀ hx0 hx.le 2
  have hK0 := Nat.cast_nonneg (α := ℝ) K
  have : (K : ℝ) * (6931471803 / 10 ^ 10) ≤ (53 / 2) ^ 2 + 3 / 1000 := by
    have := mul_le_mul_of_nonneg_left hl.le hK0; linarith only [this, hK, hxx]
  have : (K : ℝ) < 1014 := by linarith only [this]
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

theorem qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

/-- What a cell path `Bf` of the fast path promises on the word `A` of `|x|`
(`cfBigM_spec`). -/
def CfBigSpec (Bf : Mode → C64Words → Binary64 → BitVec 64 →
    BitVec 64 × Binary64 × Binary64) :
    Prop :=
  ∀ (m : Mode) {x : Binary64}, Fin64 x → ∀ {A : ℕ}, ExecFloat.Binary.toNatBits x % 2 ^ 63 =
  A →
    ExecFloat.Binary.toNatBits x < 2 ^ 63 → w716 ≤ A → A < wFast →
    let B := Bf m words x (BitVec.ofNat 64 A)
    let e := cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩
    Fin64 B.2.1 ∧ Fin64 B.2.2 ∧ 1 / 2 ^ 12 ≤ val B.2.1 ∧ val B.2.1 ≤ 3 ∧
      |val B.2.2| ≤ val B.2.1 / 2 ^ 13 ∧
      ((B.1 >>> 8).toNat : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 ∧ (B.1 >>> 8).toNat ≤ 1013 ∧
      (0 : ℝ) ≤ e.ET ∧ cfZivOK e (erfTab zE (c64Idx (BitVec.ofNat 64 A))) = true ∧
      ∃ V : ℝ, 1 / 2 ^ 8 ≤ V ∧ |val B.2.1 + val B.2.2 - V| ≤ (e.ET / e.lo + 1 / 2 ^ 62) * V ∧
        V * (2 : ℝ) ^ (-((B.1 >>> 8).toNat : ℤ)) = erfc (val x)

/-- **The fast path**, `7/16 ≤ x < 26.5`: `H + Lo` within `(ET/lo + 2^-62)·V` of
`V = 2^K·erfc x`, for the cell's `ET` and `lo`. -/
theorem cfBigM_spec (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast) :
    let B := cfBigM m words x (BitVec.ofNat 64 A)
    let e := cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩
    Fin64 B.2.1 ∧ Fin64 B.2.2 ∧ 1 / 2 ^ 12 ≤ val B.2.1 ∧ val B.2.1 ≤ 3 ∧
      |val B.2.2| ≤ val B.2.1 / 2 ^ 13 ∧
      ((B.1 >>> 8).toNat : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 ∧ (B.1 >>> 8).toNat ≤ 1013 ∧
      (0 : ℝ) ≤ e.ET ∧ cfZivOK e (erfTab zE (c64Idx (BitVec.ofNat 64 A))) = true ∧
      ∃ V : ℝ, 1 / 2 ^ 8 ≤ V ∧ |val B.2.1 + val B.2.2 - V| ≤ (e.ET / e.lo + 1 / 2 ^ 62) * V ∧
        V * (2 : ℝ) ^ (-((B.1 >>> 8).toNat : ℤ)) = erfc (val x) := by
  intro B e
  have hw716 : w716 = 0x3fdc000000000000 := rfl
  have hwF : wFast = 0x403a800000000000 := rfl
  have hv := val_word fx (by rw [hA]; unfold w716 at h1; omega)
  rw [ite_eq_left hpos, one_mul, hA] at hv
  have hx1 : 7 / 16 ≤ val x := by
    rw [hv]
    rcases (show w716 = A ∨ w716 < A by omega) with h | h
    · rw [← h]; unfold wordAbs w716; norm_num
    · have := wordAbs_lt (by unfold w716; norm_num) h
      have e : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
      rw [e] at this; exact this.le
  have hx2 : val x < 53 / 2 := by
    rw [hv]
    have := wordAbs_lt (by unfold w716 at h1; omega) h2
    have e : wordAbs wFast = 53 / 2 := by unfold wordAbs wFast; norm_num
    rwa [e] at this
  have hax : |val x| = val x := abs_of_pos (by linarith only [hx1])
  -- the pieces
  obtain ⟨N, -, hn, ft1, ht1, ht0, fa, ha, hd⟩ := cfRed_spec m fx hx1 hx2.le
  obtain ⟨fwl, hwl, hexp⟩ := cfExp_spec m ft1 fa ht1 ha hd
  have hJ := c64J_eq hn
  have hK := c64K_eq hn
  obtain ⟨fth, ftl, h27, hlt, hth1, hth2, htl, ett⟩ :=
    expTab_spec F64.CR.FastCert.exp_tab (j := N % 256) (Nat.mod_lt _ (by norm_num))
  obtain ⟨fPh, fPl, eP, hlo, hPl, hPh1, hPh2, hPP1, hz⟩ :=
    cfCell_spec m fx hA (by rw [← hw716]; exact h1) (by rw [hwF] at h2; omega)
  generalize hPd : c64CellM m words (BitVec.ofNat 64 A) = P at *
  have hP0 : 0 ≤ val P.1 := by linarith only [hPh1]
  have hPlb := abs_le.1 hPl
  obtain ⟨fQ1, fQ2, hQ1a, hQ1b, hQ2, eQ⟩ := cfNorm_spec m fPh fPl
    (by linarith only [hPlb.1, hPh1]) hPP1 hPl hPh2
  generalize hQd : cfNorm m P.1 P.2 = Q at *
  obtain ⟨fS, fL, eSL, hL, hS1, hS2⟩ := c64Comb_spec2 m fth ftl fQ1 fQ2 (hi27_self hlt h27) hth1 hth2
    hQ1a hQ1b hQ2 htl
  generalize hSLd : c64Comb m (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256))))
    (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256)))) Q.1 Q.2 = SL at *
  have hS0 : 1 / 2 ^ 11 ≤ val SL.1 := by linarith only [hS1, hQ1a]
  have hSb : val SL.1 ≤ 2 := by linarith only [hS2, hQ1b]
  have hL' : |val SL.2| ≤ val SL.1 / 2 ^ 22 := by linarith only [hL, hS1, hS0]
  have ht0' : val (cfT1 m x) = 0 ∨ (2 : ℝ) ^ (-400 : ℤ) ≤ |val (cfT1 m x)| := by
    rcases ht0 with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  obtain ⟨fH, fLo, eHL, hLo, hH1, hH2⟩ := cfMul_spec m fS fL ft1 fwl hS0 hSb hL' ht1 ht0' hwl
  have hB : B = (bits64 (c64Sh m (c64Sq m x).1) &&& 0x7ffffffffffff#64,
      cfMul m SL.1 SL.2 (cfT1 m x) (cfWl m (cfT1 m x) (cfA m x))) := by
    simp only [B, cfBigM, hJ, hPd, hQd, hSLd]
  rw [hB]
  dsimp only
  rw [hK]
  -- the cell's bounds
  have hz' := hz
  simp only [cfZivOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hlo8⟩, hETl⟩, -⟩ := hz
  -- `ζ`
  set ζ := (N : ℝ) * Real.log 2 / 256 - val x ^ 2 with hζd
  have hζ : |ζ| ≤ 3 / 1000 := by
    have a1 := abs_sub_abs_le_abs_sub ζ (val (cfT1 m x) + val (cfA m x))
    have a3 : |ζ - (val (cfT1 m x) + val (cfA m x))| = |val (cfT1 m x) + val (cfA m x) - ζ| :=
      abs_sub_comm _ _
    have a2 := abs_add_le (val (cfT1 m x)) (val (cfA m x))
    linarith only [a1, a2, a3, hd, ht1, ha]
  have hE1 : 997 / 1000 ≤ Real.exp ζ := by
    have := Real.add_one_le_exp ζ; linarith only [this, (abs_le.1 hζ).1]
  have hj : ((N % 256 : ℕ) : ℝ) ≤ 255 := by
    have := Nat.mod_lt N (show 256 > 0 by norm_num); exact_mod_cast Nat.lt_succ_iff.1 this
  have hT1 : 1 / 2 ≤ (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (-1 : ℝ) ≤ -((N % 256 : ℕ) : ℝ) / 256 by linarith only [hj])
    rw [Real.rpow_neg_one] at this; linarith only [this]
  have hET0 : (0 : ℝ) ≤ e.ET := (abs_nonneg _).trans eP
  rw [hax] at eP hlo
  have hXY : val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) * val Q.1 +
      val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) * val Q.2 +
      val (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256)))) * (val Q.1 + val Q.2) =
      (val (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256)))) +
        val (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256))))) * (val Q.1 + val Q.2) := by ring
  rw [hXY] at eSL
  have hG : |(1 + val (cfT1 m x) + val (cfWl m (cfT1 m x) (cfA m x))) - Real.exp ζ| ≤ 1 / 2 ^ 63 := by
    have : (1 + val (cfT1 m x) + val (cfWl m (cfT1 m x) (cfA m x))) - Real.exp ζ =
        val (cfT1 m x) + val (cfWl m (cfT1 m x) (cfA m x)) - (Real.exp ζ - 1) := by ring
    rw [this]; exact hexp
  have hQ : val Q.1 ≤ 2 * (val Q.1 + val Q.2) := by
    linarith only [(abs_le.1 hQ2).1, hQ1a]
  have hHL : |val (cfMul m SL.1 SL.2 (cfT1 m x) (cfWl m (cfT1 m x) (cfA m x))).1 +
      val (cfMul m SL.1 SL.2 (cfT1 m x) (cfWl m (cfT1 m x) (cfA m x))).2 -
      (val SL.1 + val SL.2) * (1 + val (cfT1 m x) + val (cfWl m (cfT1 m x) (cfA m x)))| ≤
      val SL.1 / 2 ^ 65 := eHL
  have hKl : ((N / 256 : ℕ) : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 := by
    have hN : ((N / 256 : ℕ) : ℝ) ≤ (N : ℝ) / 256 := Nat.cast_div_le
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have := mul_le_mul_of_nonneg_right hN hl.le
    have e : (N : ℝ) / 256 * Real.log 2 = N * Real.log 2 / 256 := by ring
    linarith only [this, e, (abs_le.1 hζ).2, hζd]
  have hlo6 : (1 / 2 ^ 6 : ℝ) ≤ e.lo := by have := qle hlo8; push_cast at this; exact this
  have hETl' : (e.ET : ℝ) ≤ e.lo / 2 ^ 40 := by have := qle hETl; push_cast at this; exact this
  have r := big_real2 hT1 hE1 (le_trans (by norm_num) hlo6) hlo hET0 hETl' ett eP eQ hQ eSL hL hG hHL
  have hV0 : 1 / 2 ^ 8 ≤ (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) * Real.exp ζ * erfcx (val x) := by
    have a := mul_le_mul hT1 hE1 (by norm_num) (by linarith only [hT1])
    have b := mul_le_mul a (hlo6.trans hlo) (by norm_num) (by positivity)
    have c : (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 * (997 / 1000) * (1 / 2 ^ 6) := by norm_num
    linarith only [b, c]
  refine ⟨fH, fLo, ?_, ?_, ?_, hKl, k_le2 (by linarith only [hx1]) hx2 hKl, hET0, hz', ⟨_, hV0, r, ?_⟩⟩
  · have : (1 : ℝ) / 2 ^ 12 ≤ 1 / 2 ^ 11 * (1 - 3 / 1000) := by norm_num
    have h := mul_le_mul_of_nonneg_right hS0 (by norm_num : (0 : ℝ) ≤ 1 - 3 / 1000)
    linarith only [this, h, hH1]
  · have h := mul_le_mul_of_nonneg_right hSb (by norm_num : (0 : ℝ) ≤ 1 + 3 / 1000)
    linarith only [h, hH2]
  · linarith only [hLo, hH1, hS0]
  · rw [hζd, scale_id2, erfc_eq_exp_mul_erfcx]

theorem cfBigM_specS : CfBigSpec cfBigM := fun m _ fx _ hA hpos h1 h2 => cfBigM_spec m fx hA hpos h1
  h2

end Mathri.Erfc
