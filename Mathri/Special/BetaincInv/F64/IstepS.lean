/-
The density of the program in the scale of the difference (`dnh_ok`), for `istepT`.
-/
module

public import Mathri.Special.BetaincInv.F64.DensG
import Mathri.Special.BetaincInv.F64.Dif
import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincInv.F64.LstepS
import Mathri.Special.BetaincReg.F64.LogExp
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.Special.F64.Plain
import Mathri.F64.Class
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64 Mathri.Special.BetaincReg.F64 Mathri.Special.GammaIncInv.F64
open Mathri.Special.BetaincReg.F32 (Bd)

private theorem not_inf_lt : ¬ (inf64 < (d64 0x3df0000000000000 : Binary64)) := by decide

/-- What a true comparison says of its left side. -/
theorem fin_absD {x : Binary64} (h : absD x < d64 0x3df0000000000000) : Fin64 x := by
  have hnn : ExecFloat.Binary.isNaN (absD x) = false := by
    have h := h
    rw [ExecFloat.Binary.lt_iff_compare_eq_lt] at h
    cases hn : ExecFloat.Binary.isNaN (absD x)
    · rfl
    · rw [(Model.compare_eq_none_iff _ _).2 (.inl hn)] at h; cases h
  have hw := toNatBits_lt64 x
  have hb : ExecFloat.Binary.toNatBits (absD x) = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    unfold absD
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    exact toNatBits_ofNatBits_lt _ (by omega)
  have hle := word_not_nan hnn
  rw [hb, Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63)] at hle
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x7ff0000000000000 := fun e => by
    have i : absD x = inf64 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits (absD x), hb, e]; rfl
    rw [i] at h; exact not_inf_lt h
  exact fin_of_magword (by omega)

private theorem il2_num : Fin64 (d64 0x3ff71547652b82fe) ∧ |val (d64 0x3ff71547652b82fe) - 1 / Real.log 2| ≤ 1 / 2 ^ 53 := by
  have L1 := Mathri.Real.log2_gt
  have L0 := Mathri.Real.log2_pos
  obtain ⟨fc, -⟩ := of_decodes (w := 0x3ff71547652b82fe) (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
  refine ⟨fc, ?_⟩
  have h := iln2P_ok.1.err
  have q : |1 / Real.log 2| ≤ 3 / 2 := by rw [abs_of_pos (by positivity), div_le_iff₀ L0]; linarith only [L1]
  have v2 : |val iln2P.2| ≤ 8 / 10 / 2 ^ 53 := by
    obtain ⟨-, v2⟩ := of_decodes (w := 0x3c7777d0ffda0d24) (q := 1651415998432073 / 81129638414606681695789005144064) (by decide +kernel)
    show |val (d64 0x3c7777d0ffda0d24)| ≤ _
    rw [v2]; norm_num [abs_of_pos]
  have h' : |val (d64 0x3ff71547652b82fe) + val iln2P.2 - 1 / Real.log 2| ≤ 1 / 16 / 2 ^ 100 * |1 / Real.log 2| := h
  rw [show val (d64 0x3ff71547652b82fe) - 1 / Real.log 2 = (val (d64 0x3ff71547652b82fe) + val iln2P.2 - 1 / Real.log 2) - val iln2P.2 by ring]
  exact (abs_sub _ _).trans (by linarith only [h', v2, q])

/-- **The density in the scale `2^K'`.** -/
theorem dnh_ok (f : Bool) {g E : Binary64} {κ s : ℝ} {k : BitVec 64} {K' : ℤ} (hk : (k.toNat : ℤ) = K' + 2048) (k0 : -900 ≤ K') (k1 : K' ≤ 1010)
    (κb : Bd 546 482 κ) (κ1 : κ ≤ 2 ^ 151) (s1 : s ≤ 50) (fg : Fin64 g) (hg : |val g - κ| ≤ 1 / 2 ^ 31 * κ) (fE : Fin64 E) (hE : |val E - s| ≤ (27200 * (50 - s) + 400000) / 2 ^ 52)
    (E0 : -880 < val E)
    (hK : (((xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).2.2 - k) + 0x3e8#64).toNat < (0x730#64).toNat)
    (hd : Fin64 (g * scD (((xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).2.2 - k) + 0x800#64) (xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).1) →
      1 / 2 ^ 910 < val (g * scD (((xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).2.2 - k) + 0x800#64) (xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).1)) :
    Fin64 (g * scD (((xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).2.2 - k) + 0x800#64) (xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).1) ∧
      |val (g * scD (((xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).2.2 - k) + 0x800#64) (xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0)).1) * 2 ^ K' - κ * Real.exp s| ≤
        1 / 2 ^ 27 * (κ * Real.exp s) := by
  have κ0 := κb.pos
  have L0 := Real.log_pos one_lt_two
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  obtain ⟨z1, z2⟩ := zero_num
  have hE' := abs_le.1 hE
  have s0 : -881 ≤ s := by norm_num at hE'; linarith only [hE'.2, E0, s1]
  have η1 : |val E - s| ≤ 76 / 100 / 2 ^ 27 + 1 / 100 / 2 ^ 27 := hE.trans (by norm_num; linarith only [s0])
  have E1 : val E ≤ 51 := by have := (abs_le.1 η1).2; norm_num at this; linarith only [this, s1]
  -- the argument in base 2
  obtain ⟨X, hX⟩ : ∃ X, X = val E * (1 / Real.log 2) := ⟨_, rfl⟩
  have q2 : 1 / Real.log 2 ≤ 1443 / 1000 := by rw [div_le_iff₀ L0]; linarith only [L1]
  have q0 : 0 < 1 / Real.log 2 := by positivity
  have X0 : -1271 ≤ X := by rw [hX]; have := mul_le_mul_of_nonneg_right E0.le q0.le; linarith only [this, q2]
  have X1 : X ≤ 75 := by rw [hX]; have := mul_le_mul_of_nonneg_right E1 q0.le; linarith only [this, q2]
  obtain ⟨fc, ec⟩ := il2_num
  have t3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have aE : |val E| ≤ 880 := abs_le.2 ⟨E0.le, by linarith only [E1]⟩
  obtain ⟨fT, eT⟩ := Mathri.Special.F64.mulN fE fc (X := val E) (ex := 0) (B := 1443 / 1000) (by rw [sub_self, abs_zero]) ec aE (by rw [abs_of_pos q0]; exact q2)
    (le_trans (by norm_num) (show (2 : ℝ) ^ 11 ≤ 2 ^ 1000 from pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← hX] at eT
  have eT' : |val (E * d64 0x3ff71547652b82fe) - X| ≤ 1800 / 2 ^ 52 := eT.trans (by norm_num at t3 ⊢)
  have h : Da (1800 / 2 ^ 52) (E * d64 0x3ff71547652b82fe, d64 0x0) X := by
    have := (Dw.single fT z1 z2).1.to eT'
    rwa [zero_div, zero_mul, zero_add] at this
  obtain ⟨Kx, j1, j2, j3, j4, j5, D⟩ := xp2_spec f h (by linarith only [X0]) (by linarith only [X1]) (by norm_num)
  generalize xp2 f (E * d64 0x3ff71547652b82fe, d64 0x0) = p at *
  have Kx0 : -1274 ≤ Kx := by have : ((-1274 : ℤ) : ℝ) ≤ Kx := by push_cast; linarith only [j2, X0]
                              exact_mod_cast this
  have Kx1 : Kx ≤ 76 := by have : (Kx : ℝ) ≤ ((76 : ℤ) : ℝ) := by push_cast; linarith only [j3, X1]
                           exact_mod_cast this
  have kk : -1000 ≤ Kx - K' ∧ Kx - K' < 840 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (0x3e8#64).toNat = 1000 from rfl, show (0x730#64).toNat = 1840 from rfl] at hK
    have := p.2.2.isLt; have := k.isLt
    omega
  have kn : (((p.2.2 - k) + 0x800#64).toNat : ℤ) = (Kx - K') + 2048 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, show (0x800#64).toNat = 2048 from rfl]; omega
  obtain ⟨g1, -, -, g4⟩ := scD_gen kn (by omega) (by omega) D.fh (.inr (by rw [abs_of_pos (by linarith only [j4])]; exact j5))
  have P : (0 : ℝ) < 2 ^ (Kx - K') := by positivity
  have vY := g4 (.inr (by
    rw [abs_of_pos (mul_pos (by linarith only [j4]) P)]
    have a : (2 : ℝ) ^ (-1001 : ℤ) ≤ val p.1 * 2 ^ (Kx - K') := by
      have t : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (Kx - K') := zpow_le_zpow_right₀ (by norm_num) kk.1
      have := mul_le_mul j4 t (by positivity) (by linarith only [j4])
      refine le_trans (le_of_eq ?_) this
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans a))
  generalize scD (p.2.2 - k + 0x800#64) p.1 = Y at *
  have sh := D.sh
  have er := D.err
  dsimp only at sh er
  rw [abs_of_pos (by linarith only [j4] : 0 < val p.1)] at sh
  obtain ⟨V, hV⟩ : ∃ V, V = (2 : ℝ) ^ X / 2 ^ Kx := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; have := Real.rpow_pos_of_pos two_pos X; positivity
  rw [← hV, abs_of_pos V0] at er
  have e' : |val p.1 - V| ≤ 1 / 2 ^ 40 * V := by
    have a := abs_le.1 er; have b := abs_le.1 sh
    have c : ((2 : ℝ) ^ 100 * (1800 / 2 ^ 52) + 128) / 2 ^ 100 * V ≤ 1801 / 2 ^ 52 * V := mul_le_mul_of_nonneg_right (by norm_num) V0.le
    have q : val p.1 ≤ 11 / 10 * V := by linarith only [a.2, b.1, c, V0, j4]
    exact abs_le.2 ⟨by linarith only [a.1, b.2, c, q, V0], by linarith only [a.2, b.1, c, q, V0]⟩
  -- the product
  have Yu : val Y ≤ 2 ^ 841 := by
    rw [vY]
    refine (mul_le_mul j5 (zpow_le_zpow_right₀ (by norm_num) (show Kx - K' ≤ 840 by omega)) P.le zero_le_two).trans ?_
    rw [show (840 : ℤ) = ((840 : ℕ) : ℤ) by norm_num, zpow_natCast, mul_comm, ← pow_succ]
  have Y0 : 0 < val Y := by rw [vY]; exact mul_pos (by linarith only [j4]) P
  have hg' := abs_le.1 hg
  have G0 : 0 < val g := by norm_num at hg'; linarith only [hg'.1, κ0]
  have G1 : val g ≤ 2 ^ 152 := by norm_num at hg' κ1 ⊢; linarith only [hg'.2, κ1, κ0]
  obtain ⟨W, hW⟩ : ∃ W, W = V * 2 ^ (Kx - K') := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; exact mul_pos V0 P
  have eY : |val Y - W| ≤ 1 / 2 ^ 40 * W := by
    rw [vY, hW, ← sub_mul, abs_mul, abs_of_pos P, ← mul_assoc]; exact mul_le_mul_of_nonneg_right e' P.le
  have GY : 0 < val g * val Y := mul_pos G0 Y0
  obtain ⟨fd, -, ed⟩ := op_mul fg g1 (by rw [abs_of_pos GY]; exact (mul_le_mul G1 Yu Y0.le (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [abs_of_pos GY] at ed
  have hd := hd fd
  refine ⟨fd, ?_⟩
  have Q0 := mul_pos κ0 W0
  have gy : |val g * val Y - κ * W| ≤ 11 / 10 / 2 ^ 31 * (κ * W) := by
    rw [show val g * val Y - κ * W = (val g - κ) * W + κ * (val Y - W) + (val g - κ) * (val Y - W) by ring]
    have a := mul_le_mul_of_nonneg_right hg W0.le
    have b := mul_le_mul_of_nonneg_left eY κ0.le
    have c := mul_le_mul hg eY (abs_nonneg _) (by positivity)
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos W0, abs_of_pos κ0]
    linarith only [a, b, c, Q0]
  have t91 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 910) := by norm_num
  have t91' : (0 : ℝ) < 1 / 2 ^ 910 := by positivity
  have ed' := abs_le.1 ed
  have gy' := abs_le.1 gy
  have dQ : |val (g * Y) - κ * W| ≤ 12 / 10 / 2 ^ 31 * (κ * W) := by
    generalize (1 : ℝ) / 2 ^ 1000 = u1 at *
    generalize (1 : ℝ) / 2 ^ 910 = u2 at *
    have lo : u2 ≤ 2 * (κ * W) := by norm_num at t91 ed' gy'; linarith only [hd, t91, ed'.2, gy'.2, Q0, t91']
    norm_num at t91 ed' gy' ⊢
    rw [abs_le]; constructor <;> linarith only [t91, ed'.1, ed'.2, gy'.1, gy'.2, lo, Q0]
  -- back to the density
  have R0 : (0 : ℝ) < 2 ^ K' := by positivity
  have eW : W * 2 ^ K' = Real.exp (val E) := by
    rw [hW, hV, mul_assoc, ← zpow_add₀ (by norm_num), show Kx - K' + K' = Kx by ring, div_mul_cancel₀ _ (by positivity), hX, Real.rpow_def_of_pos two_pos]
    congr 1; field_simp
  have k2 := mul_le_mul_of_nonneg_right dQ R0.le
  rw [← abs_of_pos R0, ← abs_mul, abs_of_pos R0, sub_mul, mul_assoc κ, mul_assoc _ (κ * W), mul_assoc κ, eW] at k2
  have es : Real.exp (val E) = Real.exp s * Real.exp (val E - s) := by rw [← Real.exp_add]; congr 1; ring
  have S0 := Real.exp_pos s
  have t1 : |val E - s| ≤ 1 := η1.trans (by norm_num)
  have ex := abs_le.1 (Real.abs_exp_sub_one_sub_id_le t1)
  have sq : (val E - s) ^ 2 ≤ 1 / 2 ^ 27 * |val E - s| := by
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (η1.trans (by norm_num)) (abs_nonneg _)
  have η1' := abs_le.1 η1
  have ex1 : |Real.exp (val E - s) - 1| ≤ 78 / 100 / 2 ^ 27 := by
    norm_num at sq η1 η1' ⊢; rw [abs_le]; constructor <;> linarith only [ex.1, ex.2, sq, η1, η1'.1, η1'.2]
  have T0 := mul_pos κ0 S0
  have ex2 : |κ * Real.exp (val E) - κ * Real.exp s| ≤ 78 / 100 / 2 ^ 27 * (κ * Real.exp s) := by
    rw [es, show κ * (Real.exp s * Real.exp (val E - s)) - κ * Real.exp s = (Real.exp (val E - s) - 1) * (κ * Real.exp s) by ring, abs_mul, abs_of_pos T0]
    exact mul_le_mul_of_nonneg_right ex1 T0.le
  have a := abs_le.1 k2; have b := abs_le.1 ex2
  norm_num at a b ⊢
  rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, T0]

end Mathri.Special.BetaincInv.F64
