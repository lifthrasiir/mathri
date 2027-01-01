/-
`tan(πx)` below `2^-60`, rounded in any mode by two products (`tauEnd_spec`): `x·(π_h + l)`, each rounded once, for `l` a
little below and a little above the rest of `π`. Where both round alike, that is the rounded value; they differ on
about one `x` in `2^44`. No TMD axiom is needed.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Tiny
import all Mathri.Pi.F64.AnyMode.NoFma.In
import Mathri.F64.ModeZiv
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The low part of `π` less `2^-97`. -/
def wTauLo : Nat := 0x3ca1a62633145b07

/-- The low part of `π` plus `2^-97`. -/
def wTauHi : Nat := 0x3ca1a62633145d07

/-- `2^-901`: the scaled product below. -/
def wTauScaled : BitVec 64 := 0x07a0000000000000#64

/-- `a·(π_h + l)` rounded in the mode. -/
noncomputable def tauProd (m : Mode) (w : Nat) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.fma a (ExecFloat.Binary.ofNatBits wAnPIh) (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits w) m) m

/-- `πa` rounded in the mode, or NaN. -/
noncomputable def tauEnd (m : Mode) (a : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauLo a)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauHi a)) then tauProd m wTauLo a
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `x` where it is tiny, else a zero with its sign. -/
def tauEndArg (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if alt64Cond wAnPiTiny x then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
    else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat

/-- The two products around `F(πx)` on a tiny `x`. -/
theorem tauEnd_val {m : Mode} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 901 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 60)
    (hc : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauLo x)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tauProd m wTauHi x))) :
    Fin64 (tauProd m wTauLo x) ∧ val (tauProd m wTauLo x) = Model.roundAt fmt (Real.tan (Real.pi * val x)) m := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have ax := abs_nonneg (val x)
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hlo)
  have ya : |Real.pi * val x| = Real.pi * |val x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have yhi : Real.pi * |val x| ≤ 4 * |val x| := mul_le_mul_of_nonneg_right hpi4 ax
  have ylo : 3 * |val x| ≤ Real.pi * |val x| := mul_le_mul_of_nonneg_right hpi3.le ax
  have Fy := pnf_tiny_fn Real.tan_neg pnf_tan_near (mul_ne_zero Real.pi_pos.ne' x0)
    (by rw [ya]; linarith only [yhi, hhi])
  rw [ya] at Fy
  have cH := of_decodes (w := wAnPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  have cL := of_decodes (w := wTauLo) (q := (4967757600021511 - 256) / 2 ^ 105) (by decide +kernel)
  have cU := of_decodes (w := wTauHi) (q := (4967757600021511 + 256) / 2 ^ 105) (by decide +kernel)
  push_cast at cH cL cU
  have split := abs_le.1 pi_split
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 120 * |val x| := by
    have : 2 * η ≤ 1 / 2 ^ 120 * (1 / 2 ^ 901) := by unfold η; norm_num
    exact this.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  have uu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  -- one product
  have prod : ∀ {w : ℕ} {L : ℝ}, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
      val (ExecFloat.Binary.ofNatBits w : Binary64) = L → |L| ≤ 1 / 2 ^ 52 →
      ∃ t : ℝ, |t - val x * L| ≤ 1 / 2 ^ 103 * |val x| ∧ Fin64 (tauProd m w x) ∧
        val (tauProd m w x) = Model.roundAt fmt (val x * (884279719003555 / 2 ^ 48) + t) m := by
    intro w L fw vw hL
    have b1 : |val x * L| ≤ |val x| * (1 / 2 ^ 52) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hL ax
    obtain ⟨f1, v1⟩ := mulM_spec m hx fw (by rw [vw]; linarith only [b1, hhi, big])
    rw [vw] at v1
    have e1 := roundAtM_err m (val x * L)
    rw [← v1, uu] at e1
    have b2 : |val x * (884279719003555 / 2 ^ 48)| ≤ |val x| * 4 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by positivity)]; norm_num) ax
    have b3 := abs_le_of_sub e1
    obtain ⟨f2, v2⟩ := fmaM_val m hx cH.1 f1 (by
      rw [cH.2]
      refine (abs_add_le _ _).trans ?_
      linarith only [b1, b2, b3, hη, hhi, big, ax])
    rw [cH.2] at v2
    exact ⟨_, by linarith only [e1, b1, hη, ax], f2, v2⟩
  obtain ⟨t1, e1, f1, v1⟩ := prod cL.1 cL.2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨t2, e2, -, v2⟩ := prod cU.1 cU.2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hv : val (tauProd m wTauLo x) = val (tauProd m wTauHi x) := by
    have e := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at e
    have e' : tauProd m wTauLo x = tauProd m wTauHi x := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (tauProd m wTauLo x), e, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e']
  set v := Real.tan (Real.pi * val x) with hvd
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have Fy' := abs_le.1 Fy
  have rv : val (tauProd m wTauLo x) = Model.roundAt fmt v m := by
    rcases lt_or_gt_of_ne x0 with hn | hp
    · rw [abs_of_neg hn] at e1' e2' Fy' yhi
      have q1 := mul_le_mul_of_nonneg_left split.1 (neg_nonneg.2 hn.le)
      have q2 := mul_le_mul_of_nonneg_left split.2 (neg_nonneg.2 hn.le)
      rw [v1]
      rw [v1, v2] at hv
      rw [hv]
      exact (roundAtM_squeeze m (by linarith only [e2'.1, e2'.2, Fy'.1, Fy'.2, yhi, q1, q2, hn])
        (by linarith only [e1'.1, e1'.2, Fy'.1, Fy'.2, yhi, q1, q2, hn]) hv.symm).symm
    · rw [abs_of_pos hp] at e1' e2' Fy' yhi
      have q1 := mul_le_mul_of_nonneg_left split.1 hp.le
      have q2 := mul_le_mul_of_nonneg_left split.2 hp.le
      rw [v1]
      rw [v1, v2] at hv
      exact (roundAtM_squeeze m (by linarith only [e1'.1, e1'.2, Fy'.1, Fy'.2, yhi, q1, q2, hp])
        (by linarith only [e2'.1, e2'.2, Fy'.1, Fy'.2, yhi, q1, q2, hp]) hv).symm
  exact ⟨f1, rv⟩

/-- **The tiny arguments**, rounded in the mode or NaN. -/
theorem tauEnd_spec {m : Mode} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 901 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 60) :
    tauEnd m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.tan (Real.pi * val x)) (tauEnd m x) := by
  unfold tauEnd
  split_ifs with hc
  swap
  · exact .inl rfl
  right
  obtain ⟨f1, rv⟩ := tauEnd_val hx hlo hhi hc
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have ax := abs_nonneg (val x)
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hlo)
  have ya : |Real.pi * val x| = Real.pi * |val x| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have yhi : Real.pi * |val x| ≤ 4 * |val x| := mul_le_mul_of_nonneg_right hpi4 ax
  have ylo : 3 * |val x| ≤ Real.pi * |val x| := mul_le_mul_of_nonneg_right hpi3.le ax
  have Fy := pnf_tiny_fn Real.tan_neg pnf_tan_near (mul_ne_zero Real.pi_pos.ne' x0)
    (by rw [ya]; linarith only [yhi, hhi])
  rw [ya] at Fy
  set v := Real.tan (Real.pi * val x) with hvd
  have F1 := abs_sub_abs_le_abs_sub (Real.pi * val x) v
  rw [abs_sub_comm, ya] at F1
  have F2 := abs_le_of_sub Fy
  rw [ya] at F2
  refine isRound_mid f1 rv ?_ ?_
  · have : (2 : ℝ) ^ (-900 : ℤ) = 2 * (1 / 2 ^ 901) := by
      rw [zpow_neg, show (900 : ℤ) = ((900 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ]
      field_simp
    rw [this]
    linarith only [F1, Fy, hlo, ylo, yhi, ax]
  · exact le_trans (by linarith only [F2, yhi, hhi, ax] : |v| ≤ 1) (one_le_zpow₀ (by norm_num) (by norm_num))

/-- A zero stays what it is. -/
theorem tauEnd_zero (m : Mode) : tauEnd m (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    tauEnd m (ExecFloat.Binary.ofNatBits (2 ^ 63)) = ExecFloat.Binary.ofNatBits (2 ^ 63) := by
  cases m <;> constructor <;> decide +kernel

end Mathri.Pi
