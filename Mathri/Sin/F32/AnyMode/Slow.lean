/-
The 128-bit Payne–Hanek reduction of the correctly rounded `sinf` (`Mathri.Sin.F32.CR.Slow`) in a
rounding mode `m` (`crPHFM`): the integer part does not depend on the mode, the two conversions and
the two scalings are exact in every mode, and the last addition is within `2u·|t|`: `t` is within
`2u·|T| + 2^-94` of `T` (`crPHM_spec`).
-/
import Mathri.Sin.F32.AnyMode.Core

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- `cvt64` in the mode `m`. -/
def cvtM64 (m : Mode) (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofModel (Formats.BinaryInterchange.ExecDType.convertFromInt FloatFormat.binary64
    (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)

/-- `cvt64` in the mode `m` is finite and the rounding in `m` of the signed integer. -/
theorem cvtM64_spec (m : Mode) (a : BitVec 64) :
    Fin64 (cvtM64 m a) ∧ val (cvtM64 m a) = Model.roundAt fmt (a.toInt : ℝ) m := by
  set d : FloatLib.Numerics.Dyadic :=
    { negative := decide (a.toInt < 0), significand := a.toInt.natAbs, exponent := 0 } with hdd
  have hd : d.toReal = (a.toInt : ℝ) := by
    rw [hdd]; cases a.toInt <;> simp [FloatLib.Numerics.Dyadic.toReal]
  have hb : |d.toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hd]
    have h1 := BitVec.toInt_lt (x := a)
    have h2 := BitVec.le_toInt (x := a)
    have : |a.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
    have : |(a.toInt : ℝ)| ≤ 2 ^ 63 := by rw [← Int.cast_abs]; exact_mod_cast this
    refine this.trans (le_trans ?_ (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (63 : ℤ) ≤ 1023)) big_le_posMax))
    norm_num
  obtain ⟨h1, h2⟩ := Model.Internal.Directed.roundDyadic_finite_roundAt fmt fmt_ieee m d hb
  have e : cvtM64 m a = ExecFloat.Binary.ofModel (Model.Internal.Directed.roundDyadic fmt m d) := rfl
  refine ⟨?_, ?_⟩
  · rw [e]; unfold Fin64
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  · rw [e]; unfold val
    exact (ExecFloat.Binary.toReal_ofModel _).trans (h2.trans (by rw [hd]))

/-- The reduction in the mode `m`: the reduced argument `t` and the table index. -/
def crPHFM (m : Mode) (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) : Binary64 × BitVec 32 :=
  let f := crPHW T0 T1 T2 T3 ux
  let r := f.1 + 0x80000000000000#64
  let rem := (r &&& 0xffffffffffffff#64) - 0x80000000000000#64
  let lb := f.1 &&& 0xff#64
  (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (cvtM64 m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m56) m)
      (ExecFloat.Binary.mul (cvtM64 m ((lb <<< 45) + (f.2 >>> 19)))
        (ExecFloat.Binary.ofNatBits w2m101) m) m,
    (r >>> 56).setWidth 32)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- The slow reduction in the mode `m`: `t` is within `2u·|T| + 2^-94` of `T = |x|·128/π - K`, `K ≡ idx (mod 256)`. -/
theorem crPHM_spec (m : Mode) {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {T0 T1 T2 T3 : List (BitVec 64)} (hl0 : T0.length = 256) (hl1 : T1.length = 256)
    (hl2 : T2.length = 256) (hl3 : T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 → crRowOK lo hi T0 T1 T2 T3 b = true)
    (x : Binary32) (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ K : ℤ, ((crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.toNat : ℤ) =
        K % 256 ∧
      Fin64 (crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 ∧
      |(|F32.val x| * (128 / Real.pi) - K)| ≤ 1 / 2 + 1 / 2 ^ 50 ∧
      |val (crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 -
        (|F32.val x| * (128 / Real.pi) - K)| ≤ 2 * u * |(|F32.val x| * (128 / Real.pi) - K)| + 1 / 2 ^ 94 := by
  obtain ⟨hb0, hbx⟩ := ph_word (bmin := 147) (by norm_num) x hx (by norm_num; linarith)
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h255 := F32.expField_ne_255 x hx
  have hval := F32.val_of_word x hx hb0
  generalize ExecFloat.Binary.toNatBits x = w at hw h255 hval hbx hb0 ⊢
  generalize hb : w / 2 ^ 23 % 256 = b at h255 hval hbx hb0
  have hb254 : b ≤ 254 := by omega
  -- the row
  have hrow := hrows b hbx hb254
  simp only [crRowOK, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨⟨⟨⟨hrowOK, hr0⟩, hr1⟩, hr2⟩, hr3⟩ := hrow
  set Q := phQ lo (b + 32) with hQ
  set W := (Q % 2 ^ 128).toNat with hW
  have hWlt : W < 2 ^ 128 := by
    have := Int.emod_lt_of_pos Q (by norm_num : (0 : ℤ) < 2 ^ 128)
    have := Int.emod_nonneg Q (by norm_num : (2 : ℤ) ^ 128 ≠ 0)
    omega
  have hWQ : (W : ℤ) = Q % 2 ^ 128 := by
    rw [hW, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  have hidx : ∀ (T : List (BitVec 64)), T.length = 256 → w / 2 ^ 23 % 256 % T.length = b := by
    intro T hT; rw [hT, hb]; omega
  -- the product
  have hP := crPHW_toNat T0 T1 T2 T3 w hw
    (by rw [hidx T0 hl0, hr0]; omega) (by rw [hidx T1 hl1, hr1]; omega)
    (by rw [hidx T2 hl2, hr2]; omega) (by rw [hidx T3 hl3, hr3]; omega)
  simp only [hidx T0 hl0, hidx T1 hl1, hidx T2 hl2, hidx T3 hl3, hr0, hr1, hr2, hr3] at hP
  obtain ⟨hF1, hF2⟩ := hP
  set mN := w % 2 ^ 23 + 2 ^ 23 with hmN
  have hm24 : mN < 2 ^ 24 := by omega
  have hL := crLimbs_mul (mN * (W / 2 ^ 96 % 2 ^ 32)) (mN * (W / 2 ^ 64 % 2 ^ 32))
    (mN * (W / 2 ^ 32 % 2 ^ 32)) (mN * (W % 2 ^ 32))
  simp only [] at hL
  rw [← hF1, ← hF2] at hL
  obtain ⟨hLm, -, -⟩ := hL
  have hWsplit : mN * (W / 2 ^ 96 % 2 ^ 32) * 2 ^ 96 + mN * (W / 2 ^ 64 % 2 ^ 32) * 2 ^ 64 +
      mN * (W / 2 ^ 32 % 2 ^ 32) * 2 ^ 32 + mN * (W % 2 ^ 32) = mN * W := by
    have : W = W / 2 ^ 96 % 2 ^ 32 * 2 ^ 96 + W / 2 ^ 64 % 2 ^ 32 * 2 ^ 64 +
        W / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + W % 2 ^ 32 := by omega
    conv_rhs => rw [this]
    ring
  rw [hWsplit] at hLm
  -- the words after the product
  set f := crPHW T0 T1 T2 T3 (BitVec.ofNat 32 w)
  obtain ⟨hidxw, hremw, hlow⟩ := crPH_words f.1 f.2
  generalize hF1v : f.1.toNat = F1 at hidxw hremw hlow hLm
  generalize hF2v : f.2.toNat = F2 at hlow hLm
  have hF1lt : F1 < 2 ^ 64 := hF1v ▸ f.1.isLt
  have hF2lt : F2 < 2 ^ 64 := hF2v ▸ f.2.isLt
  set J := mN * W / 2 ^ 128 with hJ
  have hmW : mN * W = F1 * 2 ^ 64 + F2 + J * 2 ^ 128 := by
    have : (F1 * 2 ^ 64 + F2) % 2 ^ 128 = F1 * 2 ^ 64 + F2 := Nat.mod_eq_of_lt (by
      have : F1 * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega)
    rw [this] at hLm
    have := Nat.div_add_mod (mN * W) (2 ^ 128)
    rw [hJ]; omega
  set c := (F1 + 2 ^ 55) / 2 ^ 64 with hc
  set idx := (F1 + 2 ^ 55) % 2 ^ 64 / 2 ^ 56 with hidxd
  set rr := (F1 + 2 ^ 55) % 2 ^ 64 % 2 ^ 56 with hrr
  have hF1d : (F1 : ℤ) = idx * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + c * 2 ^ 64 + 2 ^ 55 - 2 ^ 55 := by
    have h1 := Nat.div_add_mod (F1 + 2 ^ 55) (2 ^ 64)
    have h2 := Nat.div_add_mod ((F1 + 2 ^ 55) % 2 ^ 64) (2 ^ 56)
    omega
  set z := Q / 2 ^ 128 with hz
  have hQz : Q = W + z * 2 ^ 128 := by
    have := Int.mul_ediv_add_emod Q (2 ^ 128); rw [← hWQ] at this; linarith
  refine ⟨idx + 256 * (c + J + mN * z), ?_, ?_⟩
  · rw [show (crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 w)).2 =
      ((f.1 + 0x80000000000000#64) >>> 56).setWidth 32 from rfl, hidxw]
    have : idx < 256 := by
      have := Nat.mod_lt (F1 + 2 ^ 55) (show 2 ^ 64 > 0 by norm_num); omega
    omega
  -- the two parts of t, exactly
  obtain ⟨⟨h56f, h56v⟩, ⟨h101f, h101v⟩⟩ := crPH_consts
  push_cast at h56v h101v
  set lbN := F1 % 256 with hlbN
  set F2q := F2 / 2 ^ 19 with hF2q
  set F2r := F2 % 2 ^ 19 with hF2r
  have hlb : lbN < 256 := Nat.mod_lt _ (by norm_num)
  have hrrlt : rr < 2 ^ 56 := Nat.mod_lt _ (by norm_num)
  have hF2qb : F2q < 2 ^ 45 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hF2lt)
  have hF2rb : F2r < 2 ^ 19 := Nat.mod_lt _ (by norm_num)
  obtain ⟨qq, hqq, hqqb⟩ := crPH_div F1
  rw [← hrr, ← hlbN] at hqq
  set rem := ((f.1 + 0x80000000000000#64) &&& 0xffffffffffffff#64) - 0x80000000000000#64
  set lb := f.1 &&& 0xff#64
  have hA := cvtM64_spec m (rem - lb)
  have hB := cvtM64_spec m ((lb <<< 45) + (f.2 >>> 19))
  rw [hremw, hqq] at hA
  rw [hlow] at hB
  obtain ⟨hAf, hAv⟩ := hA
  obtain ⟨hBf, hBv⟩ := hB
  have hAv' : val (cvtM64 m (rem - lb)) = qq * 2 ^ (8 : ℤ) := by
    rw [hAv]; push_cast; rw [show ((qq : ℝ) * 256) = qq * 2 ^ (8 : ℤ) by norm_num]
    exact roundAtM_of_onGrid m (onGrid_of_int qq 8 hqqb (by norm_num))
  have hLb : |((lbN * 2 ^ 45 + F2q : ℕ) : ℤ)| < 2 ^ 53 := crPH_low hlb hF2qb
  have hBv' : val (cvtM64 m ((lb <<< 45) + (f.2 >>> 19))) = ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (0 : ℤ) := by
    rw [hBv, zpow_zero, mul_one]
    have := roundAtM_of_onGrid m (onGrid_of_int ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) 0 hLb (by norm_num))
    rw [zpow_zero, mul_one] at this; exact_mod_cast this
  have hAmS := mulM_spec m hAf h56f (by
      rw [hAv', h56v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (8 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 56)]
      have : |(qq : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hqqb.le
      calc |(qq : ℝ)| * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) ≤ 2 ^ 53 * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hAm := hAmS.1
  have hAmv : val ((ExecFloat.Binary.mul (cvtM64 m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m56) m)) = qq * 2 ^ (-48 : ℤ) := by
    rw [hAmS.2, hAv', h56v]
    rw [show (qq : ℝ) * 2 ^ (8 : ℤ) * (1 / 2 ^ 56) = qq * 2 ^ (-48 : ℤ) by norm_num; ring]
    exact roundAtM_of_onGrid m (onGrid_of_int qq (-48) hqqb (by norm_num))
  have hBmS := mulM_spec m hBf h101f (by
      rw [hBv', h101v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (0 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 101)]
      have : |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hLb.le
      calc |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) ≤
            2 ^ 53 * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hBm := hBmS.1
  have hBmv : val ((ExecFloat.Binary.mul (cvtM64 m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m101) m)) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) := by
    rw [hBmS.2, hBv', h101v]
    rw [show (((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ) * 2 ^ (0 : ℤ) * (1 / 2 ^ 101) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) by norm_num]
    exact roundAtM_of_onGrid m (onGrid_of_int _ (-101) hLb (by norm_num))
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ℝ,
      Tc = qq * 2 ^ (-48 : ℤ) + ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-101 : ℤ) := ⟨_, rfl⟩
  have hTc' : Tc = ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 + F2q / 2 ^ 101 := hTc.trans (crPH_tc hqq)
  have hTcb : |Tc| ≤ 1 / 2 + 1 / 2 ^ 56 := by
    rw [hTc']
    have h1 : (rr : ℝ) < 2 ^ 56 := by exact_mod_cast hrrlt
    have h2 : (F2q : ℝ) < 2 ^ 45 := by exact_mod_cast hF2qb
    have h3 : (0 : ℝ) ≤ rr := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ F2q := Nat.cast_nonneg _
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ F2q / 2 ^ 101 := by positivity
      have : -(1 / 2 : ℝ) ≤ ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : ((rr : ℝ) - 2 ^ 55) / 2 ^ 56 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have : (F2q : ℝ) / 2 ^ 101 ≤ 1 / 2 ^ 56 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have htfS := addM_spec m hAm hBm (by rw [hAmv, hBmv, ← hTc]; exact fin_le (by linarith))
  have htf := htfS.1
  have hte : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cvtM64 m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m56) m) (ExecFloat.Binary.mul (cvtM64 m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m101) m) m) - Tc| ≤
      2 * u * |Tc| + 2 * η := by
    rw [htfS.2, hAmv, hBmv, ← hTc]; exact roundAtM_err m _
  have hdef : (crPHFM m T0 T1 T2 T3 (BitVec.ofNat 32 w)).1 =
      ExecFloat.Binary.add (ExecFloat.Binary.mul (cvtM64 m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m56) m) (ExecFloat.Binary.mul (cvtM64 m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m101) m) m := rfl
  rw [hdef]
  refine ⟨htf, ?_⟩
  generalize val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cvtM64 m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m56) m) (ExecFloat.Binary.mul (cvtM64 m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m101) m) m) = t at hte ⊢
  -- the real identity: T - Tc = (F2 mod 2^19 + m·ε)·2^-120
  have hnear := phQ_near hlo hhi hrowOK
  rw [← hQ] at hnear
  set P : ℝ := 2 ^ (((b + 32 : ℕ) : ℤ) - 55)
  have hπ := Real.pi_pos
  have habs : |F32.val x| = mN * (P / 2 ^ 127) := by
    rw [hval, abs_mul, abs_mul]
    have hs : |(if w / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
    have hp : (2 : ℝ) ^ ((b : ℤ) - 150) = P / 2 ^ 127 := by
      rw [show (b : ℤ) - 150 = (((b + 32 : ℕ) : ℤ) - 55) + (-127) by push_cast; ring,
        zpow_add₀ two_ne_zero]
      norm_num [P]; ring
    rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity), hp, hmN]
    push_cast; ring
  have key : ((mN : ℤ) : ℝ) * Q = (((idx : ℤ) * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + (c : ℤ) * 2 ^ 64) *
      2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
    have h1 : (mN : ℤ) * Q = (((mN * W : ℕ) : ℤ)) + mN * z * 2 ^ 128 := by
      push_cast; rw [hQz]; ring
    have h2 : F2q * 2 ^ 19 + F2r = F2 := Nat.div_add_mod' F2 (2 ^ 19)
    have h3 : (F1 : ℤ) = idx * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + c * 2 ^ 64 := by linarith [hF1d]
    have hZ : (mN : ℤ) * Q = (((idx : ℤ) * 2 ^ 56 + ((rr : ℤ) - 2 ^ 55) + (c : ℤ) * 2 ^ 64) *
        2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
      rw [h1, hmW, h2]; push_cast
      linear_combination (2 ^ 64 : ℤ) * h3
    rw [← Int.cast_mul, hZ]
  set K : ℤ := idx + 256 * (c + J + mN * z) with hK
  have e : |F32.val x| * (128 / Real.pi) - K - Tc = ((F2r : ℝ) + mN * (P / Real.pi - Q)) / 2 ^ 120 := by
    rw [habs, hTc']
    push_cast at key ⊢
    rw [hK]; push_cast
    linear_combination (1 / 2 ^ 120 : ℝ) * key
  have hε : |(F2r : ℝ) + mN * (P / Real.pi - Q)| ≤ 2 ^ 19 + 2 ^ 24 := by
    have h1 : (0 : ℝ) ≤ F2r := Nat.cast_nonneg _
    have h2 : (F2r : ℝ) < 2 ^ 19 := by exact_mod_cast hF2rb
    have h3 : |(mN : ℝ) * (P / Real.pi - Q)| ≤ 2 ^ 24 := by
      rw [abs_mul, Nat.abs_cast, abs_sub_comm]
      have : (mN : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm24.le
      calc (mN : ℝ) * |(Q : ℝ) - P / Real.pi| ≤ 2 ^ 24 * 1 :=
            mul_le_mul this hnear (abs_nonneg _) (by positivity)
        _ = 2 ^ 24 := by ring
    have := abs_add_le (F2r : ℝ) (mN * (P / Real.pi - Q))
    rw [abs_of_nonneg h1] at this
    linarith
  have hd : |(|F32.val x| * (128 / Real.pi) - K) - Tc| ≤ (2 ^ 19 + 2 ^ 24) / 2 ^ 120 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 120)]
    exact div_le_div_of_nonneg_right hε (by positivity)
  generalize |F32.val x| * (128 / Real.pi) - K = T at hd ⊢
  have hu : u = 1 / 9007199254740992 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hTT : |Tc| ≤ |T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 120 := by
    have := abs_sub_abs_le_abs_sub Tc T; rw [abs_sub_comm] at hd; linarith
  constructor
  · have := abs_sub_abs_le_abs_sub T Tc
    have : (2 ^ 19 + 2 ^ 24 : ℝ) / 2 ^ 120 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 50 := by norm_num
    linarith
  · have e2 : t - T = (t - Tc) - (T - Tc) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [hu] at hte ⊢
    have h1 : 2 * (1 / 9007199254740992) * |Tc| ≤
        2 * (1 / 9007199254740992) * (|T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 120) :=
      mul_le_mul_of_nonneg_left hTT (by norm_num)
    have : 2 * (1 : ℝ) / 9007199254740992 * ((2 ^ 19 + 2 ^ 24) / 2 ^ 120) + 2 / 2 ^ 200 +
        (2 ^ 19 + 2 ^ 24) / 2 ^ 120 ≤ 1 / 2 ^ 94 := by norm_num
    linarith

end Mathri.Sin
