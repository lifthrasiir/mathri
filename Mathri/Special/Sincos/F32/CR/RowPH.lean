/-
The 128-bit Payne–Hanek reduction of `mathri_sinf_cr` (`Mathri.Sin.F32.AnyMode.Slow`) for the row kernel, whose table has
128 rows, in a rounding mode `m`: the same product, split at its seventh bit instead of its eighth.
`|x|/π = K/64 + T`, and `t` is within `2u·|T| + 2^-101` of `T` (`rowPHM_spec`).
-/
module

public import Mathri.Sin.F32.CR.Slow
public import Mathri.F64.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

/-- `2^-63`. -/
def w2m63 : Nat := 0x3c00000000000000

/-- `2^-108`. -/
def w2m108 : Nat := 0x3930000000000000

/-- The reduction in the mode `m`: the reduced argument `t` and the row. -/
def rowPHM (m : Mode) (T0 T1 T2 T3 : List (BitVec 64)) (ux : BitVec 32) : Binary64 × BitVec 32 :=
  let f := crPHW T0 T1 T2 T3 ux
  let r := f.1 + 0x100000000000000#64
  let rem := (r &&& 0x1ffffffffffffff#64) - 0x100000000000000#64
  let lb := f.1 &&& 0xff#64
  (ExecFloat.Binary.add
      (ExecFloat.Binary.mul (cvt64M m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m63) m)
      (ExecFloat.Binary.mul (cvt64M m ((lb <<< 45) + (f.2 >>> 19)))
        (ExecFloat.Binary.ofNatBits w2m108) m) m,
    (r >>> 57).setWidth 32)

/-- The words after the product: the row, the high part `rem - lb` (signed) and the low part. -/
private theorem rowPH_words (f1 f2 : BitVec 64) :
    let r := f1 + 0x100000000000000#64
    let rem := (r &&& 0x1ffffffffffffff#64) - 0x100000000000000#64
    let lb := f1 &&& 0xff#64
    ((r >>> 57).setWidth 32).toNat = (f1.toNat + 2 ^ 56) % 2 ^ 64 / 2 ^ 57 ∧
      (rem - lb).toInt = (((f1.toNat + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 : ℕ) : ℤ) - 2 ^ 56 -
        ((f1.toNat % 256 : ℕ) : ℤ) ∧
      ((lb <<< 45) + (f2 >>> 19)).toInt = ((f1.toNat % 256 * 2 ^ 45 + f2.toNat / 2 ^ 19 : ℕ) : ℤ) := by
  intro r rem lb
  have h1 := f1.isLt
  have h2 := f2.isLt
  have c55 : (0x100000000000000#64).toNat = 2 ^ 56 := rfl
  have c56 : (0x1ffffffffffffff#64).toNat = 2 ^ 57 - 1 := rfl
  have cff : (0xff#64).toNat = 2 ^ 8 - 1 := rfl
  have hr : r.toNat = (f1.toNat + 2 ^ 56) % 2 ^ 64 := by
    simp only [r]; rw [BitVec.toNat_add, c55]
  have hlb : lb.toNat = f1.toNat % 256 := by
    simp only [lb]; rw [BitVec.toNat_and, cff, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hr, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have := Nat.mod_lt (f1.toNat + 2 ^ 56) (show 2 ^ 64 > 0 by norm_num)
    omega
  · have hrem : rem.toNat = ((f1.toNat + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 + (2 ^ 64 - 2 ^ 56)) % 2 ^ 64 := by
      simp only [rem]
      rw [BitVec.toNat_sub, BitVec.toNat_and, c56, c55, Nat.and_two_pow_sub_one_eq_mod, hr]
      omega
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, hrem, hlb]
    have ha : (f1.toNat + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 < 2 ^ 57 := Nat.mod_lt _ (by norm_num)
    have hd : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
    generalize (f1.toNat + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 = a at ha ⊢
    generalize f1.toNat % 256 = d at hd ⊢
    split_ifs with h <;> push_cast <;> omega
  · have hL : ((lb <<< 45) + (f2 >>> 19)).toNat = f1.toNat % 256 * 2 ^ 45 + f2.toNat / 2 ^ 19 := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hlb,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      have : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
      omega
    rw [BitVec.toInt_eq_toNat_cond, hL]
    have : f1.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
    split_ifs with h
    · rfl
    · omega

/-- `rem - lb` is a multiple of 256, of at most 53 bits after the division. -/
private theorem rowPH_div (F1 : ℕ) : ∃ qq : ℤ,
    (((F1 + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 : ℕ) : ℤ) - 2 ^ 56 - ((F1 % 256 : ℕ) : ℤ) = qq * 256 ∧
      |qq| < 2 ^ 53 := by
  have h1 : (F1 + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 % 256 = F1 % 256 := by
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 57),
      Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 64)]
    omega
  have h2 : (F1 + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 < 2 ^ 57 := Nat.mod_lt _ (by norm_num)
  have h3 : F1 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  generalize (F1 + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 = a at h1 h2 ⊢
  generalize F1 % 256 = d at h1 h3 ⊢
  refine ⟨((a : ℤ) - 2 ^ 56 - d) / 256, ?_, ?_⟩
  · omega
  · rw [abs_lt]; constructor <;> omega

private theorem rowPH_tc {qq : ℤ} {rr lbN F2q : ℕ} (hqq : (rr : ℤ) - 2 ^ 56 - lbN = qq * 256) :
    (qq : ℝ) * 2 ^ (-55 : ℤ) + ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-108 : ℤ) =
      ((rr : ℝ) - 2 ^ 56) / 2 ^ 63 + F2q / 2 ^ 108 := by
  have hq : (qq : ℝ) * 256 = (rr : ℝ) - 2 ^ 56 - lbN := by exact_mod_cast hqq.symm
  push_cast
  rw [show (2 : ℝ) ^ (-55 : ℤ) = 1 / 2 ^ 55 by norm_num,
    show (2 : ℝ) ^ (-108 : ℤ) = 1 / 2 ^ 108 by norm_num]
  linear_combination (1 / 2 ^ 63 : ℝ) * hq

set_option maxRecDepth 10000 in
private theorem rowPH_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits w2m63 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w2m63 : Binary64) = ((1 / 2 ^ 63 : ℚ) : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits w2m108 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w2m108 : Binary64) = ((1 / 2 ^ 108 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
/-- The reduction in the mode `m`: `t` is within `2u·|T| + 2^-101` of `T = |x|/π - K/64`, `K ≡ row (mod 128)`. -/
theorem rowPHM_spec (m : Mode) {lo hi : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {T0 T1 T2 T3 : List (BitVec 64)} (hl0 : T0.length = 128) (hl1 : T1.length = 128)
    (hl2 : T2.length = 128) (hl3 : T3.length = 128)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 → crRowOK lo hi T0 T1 T2 T3 b = true)
    (x : Binary32) (hx : F32.Fin32 x) (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ K : ℤ, ((rowPHM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.toNat : ℤ) =
        K % 128 ∧
      Fin64 (rowPHM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 ∧
      |(|F32.val x| / Real.pi - K / 64)| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 50 ∧
      |val (rowPHM m T0 T1 T2 T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 -
        (|F32.val x| / Real.pi - K / 64)| ≤ 2 * u * |(|F32.val x| / Real.pi - K / 64)| + 1 / 2 ^ 101 := by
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
  have hidx : ∀ (T : List (BitVec 64)), T.length = 128 → w / 2 ^ 23 % 256 % T.length = b % 128 := by
    intro T hT; rw [hT, hb]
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
  obtain ⟨hidxw, hremw, hlow⟩ := rowPH_words f.1 f.2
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
  set c := (F1 + 2 ^ 56) / 2 ^ 64 with hc
  set idx := (F1 + 2 ^ 56) % 2 ^ 64 / 2 ^ 57 with hidxd
  set rr := (F1 + 2 ^ 56) % 2 ^ 64 % 2 ^ 57 with hrr
  have hF1d : (F1 : ℤ) = idx * 2 ^ 57 + ((rr : ℤ) - 2 ^ 56) + c * 2 ^ 64 + 2 ^ 56 - 2 ^ 56 := by
    have h1 := Nat.div_add_mod (F1 + 2 ^ 56) (2 ^ 64)
    have h2 := Nat.div_add_mod ((F1 + 2 ^ 56) % 2 ^ 64) (2 ^ 57)
    omega
  set z := Q / 2 ^ 128 with hz
  have hQz : Q = W + z * 2 ^ 128 := by
    have := Int.mul_ediv_add_emod Q (2 ^ 128); rw [← hWQ] at this; linarith
  refine ⟨idx + 128 * (c + J + mN * z), ?_, ?_⟩
  · rw [show (rowPHM m T0 T1 T2 T3 (BitVec.ofNat 32 w)).2 =
      ((f.1 + 0x100000000000000#64) >>> 57).setWidth 32 from rfl, hidxw]
    have : idx < 128 := by
      have := Nat.mod_lt (F1 + 2 ^ 56) (show 2 ^ 64 > 0 by norm_num); omega
    omega
  -- the two parts of t, exactly
  obtain ⟨⟨h56f, h56v⟩, ⟨h101f, h101v⟩⟩ := rowPH_consts
  push_cast at h56v h101v
  set lbN := F1 % 256 with hlbN
  set F2q := F2 / 2 ^ 19 with hF2q
  set F2r := F2 % 2 ^ 19 with hF2r
  have hlb : lbN < 256 := Nat.mod_lt _ (by norm_num)
  have hrrlt : rr < 2 ^ 57 := Nat.mod_lt _ (by norm_num)
  have hF2qb : F2q < 2 ^ 45 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hF2lt)
  have hF2rb : F2r < 2 ^ 19 := Nat.mod_lt _ (by norm_num)
  obtain ⟨qq, hqq, hqqb⟩ := rowPH_div F1
  rw [← hrr, ← hlbN] at hqq
  set rem := ((f.1 + 0x100000000000000#64) &&& 0x1ffffffffffffff#64) - 0x100000000000000#64
  set lb := f.1 &&& 0xff#64
  have hA := cvt64M_spec m (rem - lb)
  have hB := cvt64M_spec m ((lb <<< 45) + (f.2 >>> 19))
  rw [hremw, hqq] at hA
  rw [hlow] at hB
  obtain ⟨hAf, hAv⟩ := hA
  obtain ⟨hBf, hBv⟩ := hB
  have hAv' : val (cvt64M m (rem - lb)) = qq * 2 ^ (8 : ℤ) := by
    rw [hAv]; push_cast; rw [show ((qq : ℝ) * 256) = qq * 2 ^ (8 : ℤ) by norm_num]
    exact roundAtM_of_onGrid m (onGrid_of_int qq 8 hqqb (by norm_num))
  have hLb : |((lbN * 2 ^ 45 + F2q : ℕ) : ℤ)| < 2 ^ 53 := crPH_low hlb hF2qb
  have hBv' : val (cvt64M m ((lb <<< 45) + (f.2 >>> 19))) = ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (0 : ℤ) := by
    rw [hBv, zpow_zero, mul_one]
    have := roundAtM_of_onGrid m (onGrid_of_int ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) 0 hLb (by norm_num))
    rw [zpow_zero, mul_one] at this; exact_mod_cast this
  have hAmS := mulM_spec m hAf h56f (by
      rw [hAv', h56v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (8 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 63)]
      have : |(qq : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hqqb.le
      calc |(qq : ℝ)| * 2 ^ (8 : ℤ) * (1 / 2 ^ 63) ≤ 2 ^ 53 * 2 ^ (8 : ℤ) * (1 / 2 ^ 63) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hAm := hAmS.1
  have hAmv : val ((ExecFloat.Binary.mul (cvt64M m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m63) m)) = qq * 2 ^ (-55 : ℤ) := by
    rw [hAmS.2, hAv', h56v]
    rw [show (qq : ℝ) * 2 ^ (8 : ℤ) * (1 / 2 ^ 63) = qq * 2 ^ (-55 : ℤ) by norm_num; ring]
    exact roundAtM_of_onGrid m (onGrid_of_int qq (-55) hqqb (by norm_num))
  have hBmS := mulM_spec m hBf h101f (by
      rw [hBv', h101v]; refine fin_le ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (0 : ℤ)),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 108)]
      have : |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hLb.le
      calc |(((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ)| * 2 ^ (0 : ℤ) * (1 / 2 ^ 108) ≤
            2 ^ 53 * 2 ^ (0 : ℤ) * (1 / 2 ^ 108) := by gcongr
        _ ≤ 18446744073709551616 := by norm_num)
  have hBm := hBmS.1
  have hBmv : val ((ExecFloat.Binary.mul (cvt64M m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m108) m)) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-108 : ℤ) := by
    rw [hBmS.2, hBv', h101v]
    rw [show (((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) : ℝ) * 2 ^ (0 : ℤ) * (1 / 2 ^ 108) =
      ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-108 : ℤ) by norm_num]
    exact roundAtM_of_onGrid m (onGrid_of_int _ (-108) hLb (by norm_num))
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ℝ,
      Tc = qq * 2 ^ (-55 : ℤ) + ((lbN * 2 ^ 45 + F2q : ℕ) : ℤ) * 2 ^ (-108 : ℤ) := ⟨_, rfl⟩
  have hTc' : Tc = ((rr : ℝ) - 2 ^ 56) / 2 ^ 63 + F2q / 2 ^ 108 := hTc.trans (rowPH_tc hqq)
  have hTcb : |Tc| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 63 := by
    rw [hTc']
    have h1 : (rr : ℝ) < 2 ^ 57 := by exact_mod_cast hrrlt
    have h2 : (F2q : ℝ) < 2 ^ 45 := by exact_mod_cast hF2qb
    have h3 : (0 : ℝ) ≤ rr := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ F2q := Nat.cast_nonneg _
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ F2q / 2 ^ 108 := by positivity
      have : -(1 / 2 ^ 7 : ℝ) ≤ ((rr : ℝ) - 2 ^ 56) / 2 ^ 63 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    · have : ((rr : ℝ) - 2 ^ 56) / 2 ^ 63 ≤ 1 / 2 ^ 7 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have : (F2q : ℝ) / 2 ^ 108 ≤ 1 / 2 ^ 63 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have htfS := addM_spec m hAm hBm (by rw [hAmv, hBmv, ← hTc]; exact fin_le (by linarith))
  have htf := htfS.1
  have hte : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cvt64M m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m63) m) (ExecFloat.Binary.mul (cvt64M m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m108) m) m) - Tc| ≤
      2 * u * |Tc| + 2 * η := by
    rw [htfS.2, hAmv, hBmv, ← hTc]; exact roundAtM_err m _
  have hdef : (rowPHM m T0 T1 T2 T3 (BitVec.ofNat 32 w)).1 =
      ExecFloat.Binary.add (ExecFloat.Binary.mul (cvt64M m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m63) m) (ExecFloat.Binary.mul (cvt64M m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m108) m) m := rfl
  rw [hdef]
  refine ⟨htf, ?_⟩
  generalize val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cvt64M m (rem - lb)) (ExecFloat.Binary.ofNatBits w2m63) m) (ExecFloat.Binary.mul (cvt64M m ((lb <<< 45) + (f.2 >>> 19))) (ExecFloat.Binary.ofNatBits w2m108) m) m) = t at hte ⊢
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
  have key : ((mN : ℤ) : ℝ) * Q = (((idx : ℤ) * 2 ^ 57 + ((rr : ℤ) - 2 ^ 56) + (c : ℤ) * 2 ^ 64) *
      2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
    have h1 : (mN : ℤ) * Q = (((mN * W : ℕ) : ℤ)) + mN * z * 2 ^ 128 := by
      push_cast; rw [hQz]; ring
    have h2 : F2q * 2 ^ 19 + F2r = F2 := Nat.div_add_mod' F2 (2 ^ 19)
    have h3 : (F1 : ℤ) = idx * 2 ^ 57 + ((rr : ℤ) - 2 ^ 56) + c * 2 ^ 64 := by linarith [hF1d]
    have hZ : (mN : ℤ) * Q = (((idx : ℤ) * 2 ^ 57 + ((rr : ℤ) - 2 ^ 56) + (c : ℤ) * 2 ^ 64) *
        2 ^ 64 + ((F2q * 2 ^ 19 + F2r : ℕ) : ℤ) + ((J : ℤ) + mN * z) * 2 ^ 128 : ℤ) := by
      rw [h1, hmW, h2]; push_cast
      linear_combination (2 ^ 64 : ℤ) * h3
    rw [← Int.cast_mul, hZ]
  set K : ℤ := idx + 128 * (c + J + mN * z) with hK
  have e : |F32.val x| / Real.pi - K / 64 - Tc = ((F2r : ℝ) + mN * (P / Real.pi - Q)) / 2 ^ 127 := by
    rw [habs, hTc']
    push_cast at key ⊢
    rw [hK]; push_cast
    linear_combination (1 / 2 ^ 127 : ℝ) * key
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
  have hd : |(|F32.val x| / Real.pi - K / 64) - Tc| ≤ (2 ^ 19 + 2 ^ 24) / 2 ^ 127 := by
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 127)]
    exact div_le_div_of_nonneg_right hε (by positivity)
  generalize |F32.val x| / Real.pi - K / 64 = T at hd ⊢
  have hu : u = 1 / 9007199254740992 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hTT : |Tc| ≤ |T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 127 := by
    have := abs_sub_abs_le_abs_sub Tc T; rw [abs_sub_comm] at hd; linarith
  constructor
  · have := abs_sub_abs_le_abs_sub T Tc
    have : (2 ^ 19 + 2 ^ 24 : ℝ) / 2 ^ 127 + 1 / 2 ^ 63 ≤ 1 / 2 ^ 50 := by norm_num
    linarith
  · have e2 : t - T = (t - Tc) - (T - Tc) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [hu] at hte ⊢
    have h1 : 2 * (1 / 9007199254740992) * |Tc| ≤
        2 * (1 / 9007199254740992) * (|T| + (2 ^ 19 + 2 ^ 24) / 2 ^ 127) :=
      mul_le_mul_of_nonneg_left hTT (by norm_num)
    have : 2 * (1 : ℝ) / 9007199254740992 * ((2 ^ 19 + 2 ^ 24) / 2 ^ 127) + 2 / 2 ^ 200 +
        (2 ^ 19 + 2 ^ 24) / 2 ^ 127 ≤ 1 / 2 ^ 101 := by norm_num
    linarith

end Mathri.Special.Sincos
