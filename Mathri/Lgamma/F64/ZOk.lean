/-
The zero cells of the binary64 `lgamma` as the program reads them, from the table
`Mathri.Lgamma.F64.Data.ZT2` at the index `2·(n + 17) + [x < n]` of `x` (`n = round(x)`):

* `zt_ok`: at each index with a cell (`ZI`), the table holds that cell's words, and they pass the
  evaluation check `ZCert.wok`;
* `zpos_ok`: each cell lies at the index of its points, so that `x` outside the cell of its index
  is outside every cell;
* `zHit_spec`: the cell of the index, on `|x - ch| ≤ ρ`, is faithful;
* `zMiss`: when the test fails, `x` is outside every cell (`Mathri.Lgamma.lower_real`).
-/
module

public import Mathri.Lgamma.F64.ZTab
public import Mathri.Lgamma.F64.ZEval
public import Mathri.Lgamma.F64.Lower
public import Mathri.Erf.F32.Fn
import Mathri.Pow.F64.P0.LnOps
import Mathri.Lgamma.F64.Cert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real Mathri.F64 Mathri.Tgamma Mathri.Lgamma.F64.Data FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW erfTab decodes_dq)
open Mathri.Pow.F64.Ln (sterbenz_abs)

set_option exponentiation.threshold 2000

/-- The table as the program holds it. -/
def ZTb : List (List (BitVec 64)) := ZT2.map fun r => r.map (BitVec.ofNat 64)

/-- The column `i` of the table: `ch, cl, ρ, 2^s, kw`, then the words of the double-double cell. -/
def ztCol (i : ℕ) : List ℕ := ZTb.map fun T => erfTab T (BitVec.ofNat 32 i)

/-- What the column of an index with a cell holds. -/
def ztWant (z : ZCert) (wh wl : ℕ) : List ℕ :=
  [z.ch, z.cl, z.rw, z.Sw, z.kw, z.ws.getD 0 0, z.ws.getD 1 0, wh, wl] ++ z.ws.drop 3

/-- The check at the index `i`. -/
def ztOk (i : ℕ) : Bool :=
  ZI.getD i 30 == 30 ||
    (ZI.getD i 30 < 30 &&
      ztCol i == ztWant (zc.getD (ZI.getD i 30) zDflt) ((ztCol i).getD 7 0) ((ztCol i).getD 8 0) &&
      (zc.getD (ZI.getD i 30) zDflt).wok ((ztCol i).getD 7 0) ((ztCol i).getD 8 0))

theorem zt_ok : (List.range 64).all ztOk = true := by
  decide +kernel

/-- The cell `j` lies within `1/2` of `n = round(ch)`, at the index of its side of `n` (both sides
when it straddles `n`); `cl = 0` only at `1` and `2`. -/
def zposOk (j : ℕ) : Bool :=
  let z := zc.getD j zDflt
  let c := dq z.ch
  let r := dq z.rw
  let n : ℤ := ⌊c + 1 / 2⌋
  decide (-17 ≤ n ∧ n ≤ 8 ∧ (n : ℚ) - 1 / 2 < c - r ∧ c + r < n + 1 / 2) &&
    (decide (c + r < n) || ZI.getD (2 * (n + 17)).toNat 30 == j) &&
    (decide ((n : ℚ) ≤ c - r) || ZI.getD (2 * (n + 17) + 1).toNat 30 == j) &&
    (decide (dq z.cl ≠ 0) || decide (c = 1 ∨ c = 2))

theorem zpos_ok : (List.range 30).all zposOk = true := by
  decide +kernel

/-! ## The cell of an index -/

/-- A word of the column `i`. -/
def zCo (r : ℕ) (i : BitVec 32) : Binary64 := f64w (erfTab (ZTb.getD r []) i)

/-- The words of the double-double cell of the column `i`. -/
def zWs (i : BitVec 32) : List ℕ := (ZTb.drop 5).map fun T => erfTab T i

/-- **The zero cell** of the index `i` at `x`. -/
noncomputable def zCellAt (nf : Bool) (x : Binary64) (i : BitVec 32) : Binary64 :=
  zEv nf (zCo 0 i) (zCo 1 i) (zCo 3 i) (zCo 4 i) ⟨zWs i, 0⟩ x

private theorem col_getD (i r : ℕ) (hr : r < 23) :
    (ztCol i).getD r 0 = erfTab (ZTb.getD r []) (BitVec.ofNat 32 i) := by
  have hl : ZTb.length = 23 := by decide
  unfold ztCol
  rw [List.getD_eq_getElem _ _ (by simp [hl, hr]), List.getD_eq_getElem _ _ (by simp [hl, hr])]
  simp

private theorem zWs_eq (i : ℕ) : zWs (BitVec.ofNat 32 i) = (ztCol i).drop 5 := by
  unfold zWs ztCol; rw [List.map_drop]

/-- The cell of an index with a cell. -/
theorem zcol (i : ℕ) (hi : i < 64) (hj : ZI.getD i 30 < 30) :
    let z := zc.getD (ZI.getD i 30) zDflt
    let wh := (ztCol i).getD 7 0
    let wl := (ztCol i).getD 8 0
    z ∈ zc ∧ z.cok = true ∧ z.wok wh wl = true ∧ ztCol i = ztWant z wh wl := by
  intro z wh wl
  have h := List.all_eq_true.1 zt_ok i (List.mem_range.2 hi)
  simp only [ztOk, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨-, hc⟩, hw⟩
  · omega
  have hmem : z ∈ zc := by
    show zc.getD (ZI.getD i 30) zDflt ∈ zc
    rw [List.getD_eq_getElem _ _ (by rw [zc_length]; exact hj)]; exact List.getElem_mem _
  exact ⟨hmem, Mathri.Lgamma.F64.Cert.zok z hmem, hw, hc⟩

theorem DCell.eval_ws {ws : List ℕ} {R R' : ℚ} (m : IR.Mode) (u : Binary64) :
    (⟨ws, R⟩ : DCell).eval m u = (⟨ws, R'⟩ : DCell).eval m u := rfl

/-- The test `|x - ch| ≤ ρ` in binary64 is the test on the reals: `x - ch` is exact when either
holds. -/
theorem zTest {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) (hx : |val x| ≤ 64) {ρ : ℝ}
    (hc1 : 1 ≤ |val c|) (hc32 : |val c| ≤ 32) (hρ : ρ ≤ |val c| / 4) :
    Fin64 (x - c) ∧ (|val (x - c)| ≤ ρ ↔ |val x - val c| ≤ ρ) := by
  have hd96 : |val x - val c| ≤ 96 := by
    have := abs_sub (val x) (val c); linarith only [this, hx, hc32]
  have fd : Fin64 (x - c) := sub_fin fx fc ((hd96.trans (by norm_num : (96 : ℝ) ≤ 2 ^ 64)).trans
    (by norm_num : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ)))
  have vd := sub_val fd
  have ex : |val x - val c| ≤ |val c| / 3 → val (x - c) = val x - val c := fun h => by
    rw [vd]
    have hc2 : |val c| ≤ |val x| + |val x - val c| := by
      have := abs_sub_abs_le_abs_sub (val c) (val x); rw [abs_sub_comm] at this
      linarith only [this]
    exact sterbenz_abs (onGrid_val fx) (onGrid_val fc) (by linarith only [hc2, h])
  refine ⟨fd, fun h => ?_, fun h => ?_⟩
  · have e := rerr (val x - val c)
    rw [← vd] at e
    have k := abs_sub_abs_le_abs_sub (val x - val c) (val (x - c))
    rw [abs_sub_comm (val x - val c)] at k
    have k2 : 1 / 2 ^ 53 * |val x - val c| ≤ 1 / 2 ^ 53 * 96 :=
      mul_le_mul_of_nonneg_left hd96 (by norm_num)
    rw [← ex (by linarith only [k, e, k2, h, hρ, hc1])]; exact h
  · rw [ex (by linarith only [h, hρ, abs_nonneg (val c)])]; exact h

/-- The facts of `zposOk`. -/
theorem zpos (j : ℕ) (hj : j < 30) :
    let z := zc.getD j zDflt
    let n : ℤ := ⌊(dq z.ch : ℚ) + 1 / 2⌋
    (-17 : ℤ) ≤ n ∧ n ≤ 8 ∧ (n : ℚ) - 1 / 2 < dq z.ch - dq z.rw ∧ dq z.ch + dq z.rw < n + 1 / 2 ∧
      (dq z.ch + dq z.rw < n ∨ ZI.getD (2 * (n + 17)).toNat 30 = j) ∧
      ((n : ℚ) ≤ dq z.ch - dq z.rw ∨ ZI.getD (2 * (n + 17) + 1).toNat 30 = j) ∧
      (dq z.cl = 0 → dq z.ch = 1 ∨ dq z.ch = 2) := by
  intro z n
  have h := List.all_eq_true.1 zpos_ok j (List.mem_range.2 hj)
  simp only [zposOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun h0 => ?_⟩
  rcases h7 with h7 | h7
  · exact absurd h0 h7
  · exact h7

/-- **The cell of the index is faithful** on `|x - ch| ≤ ρ` (`x ≠ 1, 2`). -/
theorem zHit_spec (nf : Bool) {i : ℕ} (hi : i < 64) (hj : ZI.getD i 30 < 30) {x : Binary64}
    (fx : Fin64 x) (hx : |val x| ≤ 64)
    (hin : |val (x - zCo 0 (BitVec.ofNat 32 i))| ≤ val (zCo 2 (BitVec.ofNat 32 i)))
    (h12 : val x ≠ 1 ∧ val x ≠ 2) :
    Fin64 (zCellAt nf x (BitVec.ofNat 32 i)) ∧
      |val (zCellAt nf x (BitVec.ofNat 32 i)) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  obtain ⟨hmem, hc, hw, hcol⟩ := zcol i hi hj
  set z := zc.getD (ZI.getD i 30) zDflt
  generalize (ztCol i).getD 7 0 = wh at hw hcol
  generalize (ztCol i).getD 8 0 = wl at hw hcol
  obtain ⟨-, -, -, -, -, hfrw, -, he0, -, -, hrw4, hch32, -, hbin, -, -, -, -⟩ := ZCert.wok_parts hw
  obtain ⟨hok, -⟩ := ZCert.cok_spec z hc
  simp only [ZCert.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfch⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have gw : ∀ r, r < 23 → erfTab (ZTb.getD r []) (BitVec.ofNat 32 i) = (ztWant z wh wl).getD r 0 :=
    fun r hr => by rw [← col_getD i r hr, hcol]
  have e0 : zCo 0 (BitVec.ofNat 32 i) = f64w z.ch := by unfold zCo; rw [gw 0 (by norm_num)]; rfl
  have e1 : zCo 1 (BitVec.ofNat 32 i) = f64w z.cl := by unfold zCo; rw [gw 1 (by norm_num)]; rfl
  have e2 : zCo 2 (BitVec.ofNat 32 i) = f64w z.rw := by unfold zCo; rw [gw 2 (by norm_num)]; rfl
  have e3 : zCo 3 (BitVec.ofNat 32 i) = f64w z.Sw := by unfold zCo; rw [gw 3 (by norm_num)]; rfl
  have e4 : zCo 4 (BitVec.ofNat 32 i) = f64w z.kw := by unfold zCo; rw [gw 4 (by norm_num)]; rfl
  have ews : zWs (BitVec.ofNat 32 i) = (z.dc wh wl).ws := by
    rw [zWs_eq, hcol]; rfl
  obtain ⟨fch, vch⟩ := of_decodes (decodes_dq hfch)
  obtain ⟨-, vrw⟩ := of_decodes (decodes_dq hfrw)
  rw [e0, e2, vrw] at hin
  have hrw4' : (dq z.rw : ℝ) ≤ |(dq z.ch : ℝ)| / 4 := by exact_mod_cast hrw4
  have hch32' : |(dq z.ch : ℝ)| ≤ 32 := by exact_mod_cast hch32
  have hch1 : (1 : ℝ) ≤ |(dq z.ch : ℝ)| := by
    have he : (1 : ℚ) ≤ 2 ^ z.e.toNat := one_le_pow₀ (by norm_num)
    have hrw0 : (0 : ℚ) ≤ dq z.rw := by exact_mod_cast (abs_nonneg _).trans hin
    have : (1 : ℚ) ≤ |dq z.ch| := by
      split_ifs at hbin with h0
      · simp only [decide_eq_true_eq] at hbin; exact he.trans (hbin.1.trans (le_abs_self _))
      · simp only [decide_eq_true_eq] at hbin; linarith only [he, hbin.1, hrw0]
    exact_mod_cast this
  obtain ⟨-, hiff⟩ := zTest (ρ := dq z.rw) fx fch hx (by rwa [vch]) (by rwa [vch]) (by rwa [vch])
  rw [vch] at hiff
  have hex := hiff.1 hin
  have hne : dq z.cl = 0 → val x ≠ dq z.ch := fun h0 e => by
    obtain ⟨-, -, -, -, -, -, h7⟩ := zpos _ hj
    rcases h7 h0 with h | h
    · exact h12.1 (by rw [e, h]; norm_num)
    · exact h12.2 (by rw [e, h]; norm_num)
  have := zEv_spec nf z hc hw fx hex hne
  unfold zCellAt
  rw [e0, e1, e3, e4, ews]
  exact this

/-- The index of `x = n + t`: `2·(n + 17) + [x < n]`. -/
noncomputable def zIdx (x : ℝ) (n : ℤ) : ℕ := (2 * (n + 17) + if x < n then 1 else 0).toNat

/-- The column of a cell holds its `ch` and `ρ`. -/
private theorem zcol_ch {i : ℕ} (hi : i < 64) (hj : ZI.getD i 30 < 30) :
    zCo 0 (BitVec.ofNat 32 i) = f64w (zc.getD (ZI.getD i 30) zDflt).ch ∧
      zCo 2 (BitVec.ofNat 32 i) = f64w (zc.getD (ZI.getD i 30) zDflt).rw := by
  obtain ⟨-, -, -, hcol⟩ := zcol i hi hj
  generalize (ztCol i).getD 7 0 = wh at hcol
  generalize (ztCol i).getD 8 0 = wl at hcol
  constructor
  · unfold zCo; rw [← col_getD i 0 (by norm_num), hcol]; rfl
  · unfold zCo; rw [← col_getD i 2 (by norm_num), hcol]; rfl

/-- **Outside the cell of its index, `x` is outside every cell.** -/
theorem zMiss {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 64) {n : ℤ} (hn : |val x - n| ≤ 1 / 2)
    (hn1 : -17 ≤ n) (hn2 : n ≤ 8)
    (hmiss : ¬ |val (x - zCo 0 (BitVec.ofNat 32 (zIdx (val x) n)))| ≤
      val (zCo 2 (BitVec.ofNat 32 (zIdx (val x) n)))) :
    ∀ z ∈ zc, (dq z.rw : ℝ) < |val x - dq z.ch| := by
  intro z hz
  by_contra hin'
  have hin := not_lt.1 hin'
  obtain ⟨j, hj0, hz'⟩ := List.getElem_of_mem hz
  have hzj : zc.getD j zDflt = z := by rw [List.getD_eq_getElem _ _ hj0, hz']
  have hj : j < 30 := by rw [zc_length] at hj0; exact hj0
  rw [← hzj] at hin
  obtain ⟨-, -, h3, h4, h5, h6, -⟩ := zpos j hj
  set c := dq (zc.getD j zDflt).ch
  set r := dq (zc.getD j zDflt).rw
  set m : ℤ := ⌊c + 1 / 2⌋
  have h3' : ((m - 1 / 2 : ℚ) : ℝ) < ((c - r : ℚ) : ℝ) := by exact_mod_cast h3
  have h4' : ((c + r : ℚ) : ℝ) < ((m + 1 / 2 : ℚ) : ℝ) := by exact_mod_cast h4
  push_cast at h3' h4'
  have hin' := abs_le.1 hin
  have hnm : n = m := by
    have hn' := abs_le.1 hn
    have a : (n : ℝ) < m + 1 := by linarith only [hn'.1, hin'.2, h4']
    have b : (m : ℝ) < n + 1 := by linarith only [hn'.2, hin'.1, h3']
    have a' : n < m + 1 := by exact_mod_cast a
    have b' : m < n + 1 := by exact_mod_cast b
    omega
  subst hnm
  have hidx : ZI.getD (zIdx (val x) m) 30 = j := by
    unfold zIdx
    split_ifs with hlt
    · rcases h6 with h6 | h6
      · have : (m : ℝ) ≤ c - r := by exact_mod_cast h6
        linarith only [this, hin'.1, hlt]
      · exact h6
    · rcases h5 with h5 | h5
      · have : (c : ℝ) + r < m := by exact_mod_cast h5
        linarith only [this, hin'.2, hlt]
      · simpa using h5
  have hi : zIdx (val x) m < 64 := by unfold zIdx; split_ifs <;> omega
  obtain ⟨e0, e2⟩ := zcol_ch hi (by rw [hidx]; exact hj)
  rw [hidx] at e0 e2
  rw [e0, e2] at hmiss
  apply hmiss
  obtain ⟨hmem, hc, hw, -⟩ := zcol _ hi (by rw [hidx]; exact hj)
  rw [hidx] at hc hw
  obtain ⟨hok, -⟩ := ZCert.cok_spec _ hc
  simp only [ZCert.ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfch⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨-, -, -, -, -, hfrw, -, -, -, -, hrw4, hch32, -, hbin, -, -, -, -⟩ := ZCert.wok_parts hw
  obtain ⟨fch, vch⟩ := of_decodes (decodes_dq hfch)
  obtain ⟨-, vrw⟩ := of_decodes (decodes_dq hfrw)
  have hrw4' : (r : ℝ) ≤ |(c : ℝ)| / 4 := by exact_mod_cast hrw4
  have hch32' : |(c : ℝ)| ≤ 32 := by exact_mod_cast hch32
  have hch1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    have he : (1 : ℚ) ≤ 2 ^ (zc.getD j zDflt).e.toNat := one_le_pow₀ (by norm_num)
    have hrw0 : (0 : ℚ) ≤ r := by exact_mod_cast (abs_nonneg _).trans hin
    have : (1 : ℚ) ≤ |c| := by
      split_ifs at hbin with h0
      · simp only [decide_eq_true_eq] at hbin; exact he.trans (hbin.1.trans (le_abs_self _))
      · simp only [decide_eq_true_eq] at hbin; linarith only [he, hbin.1, hrw0]
    exact_mod_cast this
  obtain ⟨-, hiff⟩ := zTest (ρ := r) fx fch hx (by rwa [vch]) (by rwa [vch]) (by rwa [vch])
  rw [vrw]
  rw [vch] at hiff
  exact hiff.2 hin

/-- The index in bits, from `s = RN(x + 1.5·2^52)` holding `n + 1.5·2^52` and `neg = [x < n]`. -/
def lgZIdx (s : Binary64) (neg : Bool) : BitVec 32 :=
  (bits64 s).setWidth 32 + (bits64 s).setWidth 32 + (if neg then 35#32 else 34#32)

theorem lgZIdx_eq {s : Binary64} (fs : Fin64 s) {n : ℤ} (hs : val s = n + 6755399441055744)
    (hn1 : -17 ≤ n) (hn2 : n ≤ 8) (neg : Bool) :
    lgZIdx s neg = BitVec.ofNat 32 (2 * (n + 17) + if neg then 1 else 0).toNat := by
  have h := toNatBits_int s fs (n + 6755399441055744) (by rw [hs]; push_cast; ring)
    (by omega) (by omega)
  have h2 : (ExecFloat.Binary.toNatBits s : ℤ) % 4294967296 = (n + 4294967296) % 4294967296 := by
    have e : (ExecFloat.Binary.toNatBits s : ℤ) % 4294967296 =
        (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 % 4294967296 :=
      (Int.emod_emod_of_dvd _ (by norm_num)).symm
    rw [e, h]; omega
  unfold lgZIdx
  apply BitVec.eq_of_toNat_eq
  have hlt := toNatBits_lt64 s
  cases neg <;>
  · simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.false_eq_true,
      ↓reduceIte]
    omega

end Mathri.Lgamma
