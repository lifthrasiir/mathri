/-
The big path of the binary64 `erfc` kernel (`Mathri.Erfc.c64BigM`), `7/16 ≤ x < 27.25`: with
`K = n >> 8`, `S + L` within `31·2^-60` (relatively) of `V = 2^K·erfc x` (`c64BigM_spec`), and the
result faithful to `erfc x`: in round-to-nearest up to `27.25`, in the directed modes below `26`
(`c64BigF_spec`).

    erfc x = e^(-x²)·erfcx x,   e^(-x²) = 2^-K·2^(-j/256)·e^ζ,   ζ = n·log 2/256 - x²
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Erfc.F64.Data
public import Mathri.Real.Erfcx
import Mathri.Erfc.F64.Sq
import Mathri.Erfc.F64.Red
import Mathri.Erfc.F64.ExpPoly
import Mathri.Erfc.F64.Comb
import Mathri.Erfc.F64.Cell
import Mathri.Erfc.F64.Fin
import Mathri.Erf.F64.Poly
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Erf (erfTab)
open Mathri.Erfc.F64.Data (words)


/-- The error of the big path, on reals: `S + L` within `31·2^-60` of `V = T·e^ζ·P`. -/
private theorem big_real {T E th tl w u Ph Pl P S L z ζ : ℝ}
    (hT1 : 1 / 2 ≤ T) (hT2 : T ≤ 1) (hE : E = Real.exp ζ) (hz : |z| ≤ 292 / 100000)
    (hzζ : |z - ζ| ≤ 1 / 2 ^ 59) (hw : |w - (Real.exp z - 1)| ≤ 9 / 2 ^ 62)
    (hwb : |w| ≤ 293 / 100000) (htt : |th + tl - T| ≤ T / 2 ^ 76)
    (hu : |u - (th * w + tl * (1 + w))| ≤ 2 / 2 ^ 60)
    (hP0 : 0 < P) (hPP : |Ph + Pl - P| ≤ 1 / 2 ^ 57 * P) (hPh1 : 1 / 256 ≤ Ph) (hPh2 : Ph ≤ 1)
    (hPl : |Pl| ≤ Ph / 512)
    (hSL : |S + L - (th * Ph + th * Pl + u * (Ph + Pl))| ≤ 6 * Ph / 2 ^ 60) :
    |S + L - T * E * P| ≤ 31 / 2 ^ 60 * (T * E * P) ∧ 1 / 2 ^ 11 ≤ T * E * P ∧ T * E * P ≤ 3 := by
  -- `E = e^ζ ∈ [0.997, 1.007]`
  have hζ : |ζ| ≤ 3 / 1000 := by
    have := abs_sub_abs_le_abs_sub ζ z
    rw [abs_sub_comm] at hzζ
    have h := abs_sub_abs_le_abs_sub z ζ
    have h2 : |ζ| ≤ |z| + |z - ζ| := by
      have := abs_sub_abs_le_abs_sub ζ z; rw [abs_sub_comm] at this; linarith only [this]
    rw [abs_sub_comm] at hzζ
    linarith only [h2, hz, hzζ]
  have hE1 : 997 / 1000 ≤ E := by
    rw [hE]; have := Real.add_one_le_exp ζ; linarith only [this, (abs_le.1 hζ).1]
  have hE2 : E ≤ 1007 / 1000 := by
    rw [hE]
    have := Real.abs_exp_sub_one_le (x := ζ) (by linarith only [hζ])
    linarith only [(abs_le.1 this).2, hζ]
  -- `|e^z - E| ≤ E·(2^-59 + 2^-118)`
  set d := z - ζ with hd
  have hd1 : |d| ≤ 1 := hzζ.trans (by norm_num)
  have hexp : |Real.exp z - E| ≤ E * (1 / 2 ^ 59 + 1 / 2 ^ 118) := by
    have e : Real.exp z - E = E * (Real.exp d - 1) := by
      rw [hE, hd, mul_sub, ← Real.exp_add]; ring_nf
    have h1 := Real.abs_exp_sub_one_sub_id_le hd1
    have h2 : |Real.exp d - 1| ≤ |d| + d ^ 2 := by
      have := abs_add_le (Real.exp d - 1 - d) d
      rw [sub_add_cancel] at this
      linarith only [this, h1]
    have hdd : d ^ 2 ≤ 1 / 2 ^ 118 := by
      rw [← sq_abs]
      have := mul_le_mul hzζ hzζ (abs_nonneg d) (by norm_num)
      rw [← sq] at this; linarith only [this]
    rw [e, abs_mul, abs_of_pos (by linarith only [hE1])]
    exact mul_le_mul_of_nonneg_left (by linarith only [h2, hzζ, hdd]) (by linarith only [hE1])
  -- `a = th + u` against `X = T·E`
  set X := T * E with hX
  have hTX : T * (997 / 1000) ≤ X := mul_le_mul_of_nonneg_left hE1 (by linarith only [hT1])
  have hX2 : X ≤ 1007 / 1000 := by
    have := mul_le_mul hT2 hE2 (by linarith only [hE1]) zero_le_one; linarith only [this]
  have ha : |th + u - X| ≤ 85 / 10 * X / 2 ^ 60 := by
    have e : th + u - X = (u - (th * w + tl * (1 + w))) + (th + tl - T) * (1 + w) +
        T * (w - (Real.exp z - 1)) + T * (Real.exp z - E) := by rw [hX]; ring
    have w1 : |1 + w| ≤ 1003 / 1000 := by
      rw [abs_le]; constructor <;> linarith only [(abs_le.1 hwb).1, (abs_le.1 hwb).2]
    have t2 : |(th + tl - T) * (1 + w)| ≤ T / 2 ^ 76 * (1003 / 1000) := by
      rw [abs_mul]; exact mul_le_mul htt w1 (abs_nonneg _) (by linarith only [hT1])
    have t3 : |T * (w - (Real.exp z - 1))| ≤ T * (9 / 2 ^ 62) := by
      rw [abs_mul, abs_of_pos (by linarith only [hT1])]
      exact mul_le_mul_of_nonneg_left hw (by linarith only [hT1])
    have t4 : |T * (Real.exp z - E)| ≤ T * (E * (1 / 2 ^ 59 + 1 / 2 ^ 118)) := by
      rw [abs_mul, abs_of_pos (by linarith only [hT1])]
      exact mul_le_mul_of_nonneg_left hexp (by linarith only [hT1])
    rw [e]
    have a1 := abs_add_le ((u - (th * w + tl * (1 + w))) + (th + tl - T) * (1 + w) +
      T * (w - (Real.exp z - 1))) (T * (Real.exp z - E))
    have a2 := abs_add_le ((u - (th * w + tl * (1 + w))) + (th + tl - T) * (1 + w))
      (T * (w - (Real.exp z - 1)))
    have a3 := abs_add_le (u - (th * w + tl * (1 + w))) ((th + tl - T) * (1 + w))
    have t4' : T * (E * (1 / 2 ^ 59 + 1 / 2 ^ 118)) = X * (1 / 2 ^ 59 + 1 / 2 ^ 118) := by
      rw [hX]; ring
    rw [t4'] at t4
    linarith only [a1, a2, a3, hu, t2, t3, t4, hTX, hT1]
  have haX : |th + u| ≤ 101 / 100 * X := by
    have := abs_sub_abs_le_abs_sub (th + u) X
    have hX0 : 0 ≤ X := by linarith only [hTX, hT1]
    rw [abs_of_nonneg hX0] at this; linarith only [this, ha, hX0]
  -- the product
  set V := X * P with hV
  have hXP : X * (997 / 2000) ≤ X := by linarith only [hTX, hT1]
  have hPV : 4985 / 10000 * P ≤ V := by
    have : 4985 / 10000 ≤ X := by linarith only [hTX, hT1]
    exact mul_le_mul_of_nonneg_right this hP0.le
  have hPh : Ph ≤ 10021 / 10000 * P := by
    have h1 := (abs_le.1 hPP).2; have h2 := (abs_le.1 hPl).1
    linarith only [h1, h2, hP0]
  have e : S + L - V = (S + L - (th * Ph + th * Pl + u * (Ph + Pl))) + (th + u) * (Ph + Pl - P) +
      (th + u - X) * P := by rw [hV]; ring
  have b2 : |(th + u) * (Ph + Pl - P)| ≤ 101 / 100 * X * (1 / 2 ^ 57 * P) := by
    rw [abs_mul]; exact mul_le_mul haX hPP (abs_nonneg _) (by linarith only [hTX, hT1])
  have b3 : |(th + u - X) * P| ≤ 85 / 10 * X / 2 ^ 60 * P := by
    rw [abs_mul, abs_of_pos hP0]; exact mul_le_mul_of_nonneg_right ha hP0.le
  have b2' : 101 / 100 * X * (1 / 2 ^ 57 * P) = 101 / 100 / 2 ^ 57 * V := by rw [hV]; ring
  have b3' : 85 / 10 * X / 2 ^ 60 * P = 85 / 10 / 2 ^ 60 * V := by rw [hV]; ring
  rw [b2'] at b2; rw [b3'] at b3
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    have a1 := abs_add_le ((S + L - (th * Ph + th * Pl + u * (Ph + Pl))) +
      (th + u) * (Ph + Pl - P)) ((th + u - X) * P)
    have a2 := abs_add_le (S + L - (th * Ph + th * Pl + u * (Ph + Pl))) ((th + u) * (Ph + Pl - P))
    linarith only [a1, a2, hSL, b2, b3, hPh, hPV, hP0]
  · have : 1 / 257 ≤ P := by
      have h1 := (abs_le.1 hPP).2; have h2 := (abs_le.1 hPl).1
      linarith only [h1, h2, hPh1, hP0]
    linarith only [hPV, this]
  · have : P ≤ 2 := by
      have h1 := (abs_le.1 hPP).1; have h2 := (abs_le.1 hPl).2
      linarith only [h1, h2, hPh2, hP0]
    have := mul_le_mul hX2 this hP0.le (by norm_num)
    linarith only [this]

/-- The table index. -/
theorem c64J_eq {n : BitVec 64} {N : ℕ} (h : n.toNat = N) : c64J n = BitVec.ofNat 32 (N % 256) := by
  apply BitVec.eq_of_toNat_eq
  unfold c64J
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, h, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (255 : ℕ) % 2 ^ 64 = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]

/-- The binade shift. -/
theorem c64K_eq {n : BitVec 64} {N : ℕ} (h : n.toNat = N) : (n >>> 8).toNat = N / 256 := by
  rw [BitVec.toNat_ushiftRight, h, Nat.shiftRight_eq_div_pow]

/-- `2^(-j/256)` against `2^-K` and `e^(n·log 2/256)`. -/
private theorem scale_id (x P : ℝ) (N : ℕ) :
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

set_option maxRecDepth 8000 in
/-- **The big path**: `S + L` within `31·2^-60` of `V = 2^K·erfc x`. -/
theorem c64BigM_spec (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wZero) :
    let B := c64BigM m words x (BitVec.ofNat 64 A)
    Fin64 B.2.1 ∧ Fin64 B.2.2 ∧ 1 / 2 ^ 11 ≤ val B.2.1 ∧ val B.2.1 ≤ 2 ∧
      |val B.2.2| ≤ |val B.2.1| / 4 ∧ |val B.2.2| ≤ 1 ∧
      ((B.1 >>> 8).toNat : ℝ) * Real.log 2 ≤ val x ^ 2 + 3 / 1000 ∧
      ∃ V : ℝ, 1 / 2 ^ 11 ≤ V ∧ V ≤ 3 ∧ |val B.2.1 + val B.2.2 - V| ≤ 31 / 2 ^ 60 * V ∧
        V * (2 : ℝ) ^ (-((B.1 >>> 8).toNat : ℤ)) = erfc (val x) := by
  intro B
  -- `x` itself
  have hw716 : w716 = 0x3fdc000000000000 := rfl
  have hwZ : wZero = 0x403b400000000000 := rfl
  have hv := val_word fx (by rw [hA]; unfold w716 at h1; omega)
  rw [ite_eq_left hpos, one_mul, hA] at hv
  have hx1 : 7 / 16 ≤ val x := by
    rw [hv]
    rcases (show w716 = A ∨ w716 < A by omega) with h | h
    · rw [← h]; unfold wordAbs w716; norm_num
    · have := wordAbs_lt (by unfold w716; norm_num) h
      have e : wordAbs w716 = 7 / 16 := by unfold wordAbs w716; norm_num
      rw [e] at this; exact this.le
  have hx2 : val x < 109 / 4 := by
    rw [hv]
    have := wordAbs_lt (by unfold w716 at h1; omega) h2
    have e : wordAbs wZero = 109 / 4 := by unfold wordAbs wZero; norm_num
    rwa [e] at this
  have hax : |val x| = val x := abs_of_pos (by linarith only [hx1])
  have ha1 : 7 / 16 ≤ |val x| := by rw [hax]; exact hx1
  have ha2 : |val x| ≤ 28 := by rw [hax]; linarith only [hx2]
  -- the pieces
  obtain ⟨fXh, fXl, -⟩ := c64Sq_spec m fx ha1 ha2
  obtain ⟨N, -, hn, fz, hz, ez⟩ := c64Red_spec m fx ha1 ha2
  obtain ⟨fw, ew, hwb⟩ := c64W_spec m fz hz
  have hJ := c64J_eq hn
  have hK := c64K_eq hn
  obtain ⟨fth, ftl, h27, hlt, ht1, ht2, htl, ett⟩ :=
    expTab_spec F64.Cert.exp_tab (j := N % 256) (Nat.mod_lt _ (by norm_num))
  obtain ⟨fu, eu, hub⟩ := c64U_spec m fth ftl fw (by linarith only [ht1]) ht2 htl hwb
  obtain ⟨fPh, fPl, eP, hPl, hPh1, hPh2⟩ := c64Cell_spec m fx hA (by rw [← hw716]; exact h1)
    (by rw [← hwZ]; exact h2)
  obtain ⟨fS, fL, eSL, hL, hS1, hS2⟩ := c64Comb_spec m fth fu fPh fPl
    (Erf.hi27_self hlt h27) ht1 ht2 (by linarith only [hPh1]) hPh2 hPl (by linarith only [hub])
  have hB : B = (bits64 (c64Sh m (c64Sq m x).1) &&& 0x7ffffffffffff#64,
      c64Comb m (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256))))
        (c64U m (f64w (erfTab words.H (BitVec.ofNat 32 (N % 256))))
          (f64w (erfTab words.L (BitVec.ofNat 32 (N % 256)))) (c64W m (c64Z m
            (sub64M m (c64Sh m (c64Sq m x).1) (f64w wSH)) (c64Sq m x).1 (c64Sq m x).2)))
        (c64CellM m words (BitVec.ofNat 64 A)).1 (c64CellM m words (BitVec.ofNat 64 A)).2) := by
    simp only [B, c64BigM, hJ]
  rw [hB]
  dsimp only
  rw [hK]
  rw [hax] at eP
  have hxB : ((xB : ℚ) : ℝ) = 1 / 2 ^ 57 := by unfold xB; push_cast; ring
  rw [hxB] at eP
  have hj : ((N % 256 : ℕ) : ℝ) ≤ 255 := by
    have := Nat.mod_lt N (show 256 > 0 by norm_num); exact_mod_cast Nat.lt_succ_iff.1 this
  have hT1 : 1 / 2 ≤ (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (-1 : ℝ) ≤ -((N % 256 : ℕ) : ℝ) / 256 by linarith only [hj])
    rw [Real.rpow_neg_one] at this; linarith only [this]
  have hT2 : (2 : ℝ) ^ (-((N % 256 : ℕ) : ℝ) / 256) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have := Nat.cast_nonneg (α := ℝ) (N % 256); linarith only [this])
  obtain ⟨r1, r2, r3⟩ := big_real hT1 hT2 rfl hz ez ew hwb ett eu (erfcx_pos _) eP (by linarith only [hPh1]) hPh2 hPl eSL
  refine ⟨fS, fL, ?_, ?_, ?_, ?_, ?_, _, r2, r3, r1, ?_⟩
  · have : (1 : ℝ) / 2 ^ 11 ≤ 1 / 2 ^ 8 / 3 := by norm_num
    linarith only [this, hPh1, hS1]
  · linarith only [hS2, hPh2]
  · have hP3 : 0 ≤ val (c64CellM m words (BitVec.ofNat 64 A)).1 / 3 := by linarith only [hPh1]
    rw [abs_of_nonneg (hP3.trans hS1)]; linarith only [hL, hS1, hPh1]
  · linarith only [hL, hPh2]
  · have hN : ((N / 256 : ℕ) : ℝ) ≤ (N : ℝ) / 256 := Nat.cast_div_le
    have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    have := mul_le_mul_of_nonneg_right hN hl.le
    have h3 := (abs_le.1 ez).1
    have h4 := (abs_le.1 hz).2
    have e : (N : ℝ) / 256 * Real.log 2 = N * Real.log 2 / 256 := by ring
    linarith only [this, h3, h4, e]
  · rw [scale_id, erfc_eq_exp_mul_erfcx]

/-- `K ≤ k` from `K·log 2 ≤ x² + 3/1000` and `x < b`. -/
private theorem k_le {K : ℕ} {x b : ℝ} (k : ℕ) (hx0 : 0 ≤ x) (hx : x < b)
    (hK : (K : ℝ) * Real.log 2 ≤ x ^ 2 + 3 / 1000) (hb : (b ^ 2 + 3 / 1000) / (6931471803 / 10 ^ 10) ≤ k) :
    K ≤ k := by
  have hl := Real.log_two_gt_d9
  have hxx : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0 hx.le 2
  have hK0 := Nat.cast_nonneg (α := ℝ) K
  have : (K : ℝ) * (6931471803 / 10 ^ 10) ≤ b ^ 2 + 3 / 1000 := by
    have := mul_le_mul_of_nonneg_left hl.le hK0; linarith only [this, hK, hxx]
  have : (K : ℝ) ≤ k := by
    rw [div_le_iff₀ (by norm_num)] at hb; linarith only [this, hb]
  exact_mod_cast this

/-- **Round-to-nearest**, `7/16 ≤ x < 27.25`. -/
theorem c64BigF_rn {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wZero) :
    Fin64 (c64BigF false .nearest words x (BitVec.ofNat 64 A)) ∧
      |val (c64BigF false .nearest words x (BitVec.ofNat 64 A)) - erfc (val x)| ≤
        ulp (erfc (val x)) := by
  obtain ⟨fS, fL, hS1, hS2, -, hL1, hK, V, hV1, hV3, hSL, hVe⟩ := c64BigM_spec .nearest fx hA hpos h1 h2
  have hx := word_cmp fx (c := wZero) (by unfold wZero; norm_num)
  have hx2 := hx.1 (by rw [hA]; exact h2)
  have e : wordAbs wZero = 109 / 4 := by unfold wordAbs wZero; norm_num
  rw [e] at hx2
  have hx0 : 0 ≤ val x := by
    have := val_word fx (by rw [hA]; unfold w716 at h1; omega)
    rw [ite_eq_left hpos, one_mul] at this; rw [this]; exact (wordAbs_pos _).le
  rw [abs_of_nonneg hx0] at hx2
  have hk := k_le 1200 hx0 hx2 hK (by norm_num)
  have := c64BigFin_rn fS fL (by rw [abs_of_nonneg (by linarith only [hS1])]; exact hS2) hL1 hV1 hV3 hSL hk
  rw [hVe] at this
  exact this

/-- **The directed modes**, `7/16 ≤ x < 26`. -/
theorem c64BigF_dir {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wAlt) :
    Fin64 (c64BigF true m words x (BitVec.ofNat 64 A)) ∧
      |val (c64BigF true m words x (BitVec.ofNat 64 A)) - erfc (val x)| ≤ ulp (erfc (val x)) := by
  obtain ⟨fS, fL, hS1, hS2, hL, -, hK, V, hV1, -, hSL, hVe⟩ :=
    c64BigM_spec m fx hA hpos h1 (by unfold wAlt at h2; unfold wZero; omega)
  have hx := word_cmp fx (c := wAlt) (by unfold wAlt; norm_num)
  have hx2 := hx.1 (by rw [hA]; exact h2)
  have e : wordAbs wAlt = 26 := by unfold wordAbs wAlt; norm_num
  rw [e] at hx2
  have hx0 : 0 ≤ val x := by
    have := val_word fx (by rw [hA]; unfold w716 at h1; omega)
    rw [ite_eq_left hpos, one_mul] at this; rw [this]; exact (wordAbs_pos _).le
  rw [abs_of_nonneg hx0] at hx2
  have hk := k_le 1000 hx0 hx2 hK (by norm_num)
  have hV0 : 0 ≤ V := by linarith only [hV1]
  have := c64BigFin_dir hm fS fL hS1 hS2 hL hV1
    (hSL.trans (mul_le_mul_of_nonneg_right (by norm_num) hV0)) hk
  rw [hVe] at this
  exact this

end Mathri.Erfc
