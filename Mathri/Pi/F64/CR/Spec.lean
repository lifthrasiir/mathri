/-
The promise of the correctly rounded binary64 `sinpi` and `cospi` (`Mathri.Pi.ppCRFn`): it meets
`PiSpec64 _ _ none` on any table whose kernel `c64FKer` keeps its promise (`C64KerOK`), under the
axioms `Mathri.TMD.sinpi_tmd`, `cospi_tmd` and `pix_tmd`. Likewise `tanpi` (`Mathri.Pi.ppTanCRFn`)
on any table whose fast kernel keeps its promise (`C64KerPTOK`), under `Mathri.TMD.tanpi_tmd` and
`pix_tmd`; and generically on a double-double and a kernel (`ppTanCRFD_spec`), for the variant
without FMA.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.CR.Fn
public import Mathri.Pi.F32.Spec

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 10000

/-! ## Below `2^-60` -/

/-- The integer path of `sinpi` below `2^-60` is `tinyWord`. -/
theorem ppTinyCR_sin {x : Binary64} (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52) :
    ppTinyCR false x = ExecFloat.Binary.ofNatBits (tinyWord (ExecFloat.Binary.toNatBits x)) := by
  show (tinyCallP []).evalP _ _ = _
  rw [tinyCallP_eval _ _ (by rw [F64.word64_toNat]; exact ht), F64.word64_toNat]

/-- At `±0` the word is `±0`. -/
private theorem tinyWord_zero {X : ℕ} (h : X % 2 ^ 63 = 0) : tinyWord X = X / 2 ^ 63 * 2 ^ 63 := by
  have hE : tE X = 0 := by unfold tE; omega
  have hM : tM X = 0 := by unfold tM; simp only [hE, ↓reduceIte]; omega
  have hR : tR X = 0 := by unfold tR; rw [hM]; simp
  have hK : tK X = 0 := by unfold tK; rw [hR]; norm_num
  have hEE : tEE X = 1 := by unfold tEE; simp only [hE, ↓reduceIte]
  unfold tinyWord
  rw [hK, hR, hEE]
  norm_num

theorem ppTinyCR_zero (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) :
    ExecFloat.Binary.toNatBits (ppTinyCR false x) = ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    rcases eq_zero_word hx h0 with e | e <;> rw [e,
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)] <;> norm_num
  rw [ppTinyCR_sin (by omega), tinyWord_zero hw,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; have := toNatBits_lt64 x; omega)]

/-- **`RN(sin(πx)) = RN(πx)`** below `2^-60` (axiom `Mathri.TMD.pix_tmd`). -/
private theorem tiny_sinpi_rn {x : Binary64} (hx : Fin64 x) (hs : |val x| < 1 / 2 ^ 60) (h0 : val x ≠ 0) :
    Model.roundAt fmt (Real.sin (Real.pi * val x)) = Model.roundAt fmt (Real.pi * val x) := by
  have key : ∀ y : Binary64, Fin64 y → 0 < val y → val y < 1 / 2 ^ 60 →
      Model.roundAt fmt (Real.sin (Real.pi * val y)) = Model.roundAt fmt (Real.pi * val y) := by
    intro y hy h1 h2
    have hb := tiny_sin (X := val y) (by rwa [abs_of_pos h1])
    have hp : 0 < Real.pi * val y := mul_pos Real.pi_pos h1
    rw [abs_of_pos hp] at hb
    refine round_eq_of_tmd64 (by positivity) (pix_tmd y hy h1 h2) (hb.trans (le_of_eq ?_))
    ring
  rcases lt_or_gt_of_ne h0 with h | h
  · have := key (-x) (neg_fin hx) (by rw [val_neg hx]; linarith)
      (by rw [val_neg hx]; rw [abs_of_neg h] at hs; exact hs)
    rw [val_neg hx, mul_neg, Real.sin_neg, Model.roundAt_neg_nearest, Model.roundAt_neg_nearest,
      neg_inj] at this
    exact this
  · exact key x hx h (by rwa [abs_of_pos h] at hs)

/-! ## The accuracy -/

private theorem acc_none_grid {d : Binary64} {v : ℝ} (hf : Fin64 d) (hv : val d = v) : Acc64 none d v :=
  ⟨hf, by rw [← hv, roundAt_of_onGrid (onGrid_val hf)]⟩

private theorem fin_of_test {k : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat) : Fin64 k := by
  rw [F64.word64_abs_toNat, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl] at h
  exact (fin_iff_word64 k).2 (by omega)

/-- **A correctly rounded `sin` kernel's promise** on a double-double within `ε·|r| + δ` of `r`,
its low part at most `2^-51` of the high one and `lam`: `C64KerOK.of_abs` at `2^-84`, `2^-102` and
`2^-135`, `Mathri.NoFma.NfCRKerOK` at `2^-76`, `2^-69` and `2^-126`. -/
def SinCRKerOKe (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (lam ε δ : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + lam →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ ε * |r| + δ → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨
      (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.sin X))

/-- The correctly rounded `sinpi` or `cospi` on a double-double `dd` and a kernel `ker`. -/
def ppCRFD (dd : Binary64 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (cos : Bool) : Binary64 → Binary64 :=
  ppFG (ppFnOf cos) (ppMainG (ppFnOf cos) (ppRestCRK (ppKtD dd (crKerG ker cos)) (ppFnOf cos) (accF cos)))
    (ppTinyCR cos)

set_option maxHeartbeats 4000000 in
/-- **The correctly rounded result off the zeros and poles**, on a double-double and a kernel that
keep their promises at the same `ε` and `δ`. -/
theorem ppCRFD_acc {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ} (hd : PPDDOKl dd lam ε δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hok : SinCRKerOKe ker lam ε δ) (cos : Bool)
    {x : Binary64} (hx : Fin64 x) (hns : ¬ pifSpecial (ppFnOf cos) (val x)) :
    Acc64 none (ppCRFD dd ker cos x) (pifR (ppFnOf cos) (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  unfold ppCRFD
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny _ _ _ hx ht
    rw [e]
    cases cos
    · have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
      rw [ppTinyCR_sin ht]
      obtain ⟨hf, hv⟩ := tinyWord_pix hx ht hs h0
      refine ⟨hf, ?_⟩
      rw [hv]
      exact (tiny_sinpi_rn hx hs h0).symm
    · obtain ⟨hf, hv⟩ := one_decodes64
      refine ⟨hf, ?_⟩
      show val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = _
      rw [hv]
      have : |Real.pi * val x| < 1 / 2 ^ 27 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := Real.pi_lt_four
        nlinarith [abs_nonneg (val x)]
      exact (Mathri.Cos.roundAt_cos_tiny64 this).symm
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · obtain ⟨e, haf, hav, hlo, hhi⟩ := ppFG_main _ _ _ hx (by omega) hm
    rw [e]
    have hnsA := pifSpecial_abs hns
    set a := absW x
    rw [← hav] at hlo hhi hnsA
    by_cases hn2 : ∃ n : ℤ, 2 * val a = n
    · -- an exact point
      obtain ⟨n, hn⟩ := hn2
      rw [ppMainG_exact _ _ _ haf hlo hhi hn]
      have hd := ppPos_exact_acc (ppKtD dd (crKerG ker cos)) (ppFnOf cos) haf hlo hhi hn hnsA
      rw [ppPos_exact (ppKtD dd (crKerG ker cos)) _ haf hlo hhi hn] at hd
      set tab := (ppTab (ppFnOf cos)).getD (n % 4).toNat 0
      have htab : tab = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits tab.toNat : Binary64)) := by
        rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact BitVec.isLt _),
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [htab]
      refine sgn_val _ (R := Model.roundAt fmt) (Model.roundAt_neg_nearest fmt) hx (by omega) hd.1 ?_
      rw [hd.2, hav, roundAt_of_onGrid (by rw [← hav, ← hd.2]; exact onGrid_val hd.1)]
    · -- the kernel, then the accurate path
      obtain ⟨hne, K, m, hidx, hft, htb, hz, hX⟩ := pp_t_in haf hlo hhi (fun n h => hn2 ⟨n, h⟩)
      obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd hft htb hz
      have hrb := pp_r_le htb
      set r := val (ppRed a).1 * Real.pi / 128 with hr
      unfold ppMainG
      simp only [hne, ite_false]
      unfold ppRestCRK ppKtD
      simp only
      set t := (ppRed a).1
      set i := ppIdx (ppRed a).2
      have hgA := onGrid_val haf
      have hA0 : 0 ≤ val a := le_trans (two_zpow_pos _).le hlo
      -- the kernel's promise
      have hk : ¬ Fin64 (crKerG ker cos i (dd t).1 (dd t).2) ∨
          (Fin64 (crKerG ker cos i (dd t).1 (dd t).2) ∧
            val (crKerG ker cos i (dd t).1 (dd t).2) = Model.roundAt fmt (pifR (ppFnOf cos) (val a))) := by
        cases cos
        · have hS : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a)| :=
            sin_pi_lower64 hgA hlo (fun n h => hn2 ⟨2 * n, by rw [h]; push_cast; ring⟩)
          have hsX : Real.sin (Real.pi * val a) = Real.sin (K * Real.pi / 128 + r) := by
            rw [hX, Real.sin_add_int_mul_two_pi]
          exact hok hidx frh frl hh hl hrh0 hsX hrb hred hS
        · have hC : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * val a)| :=
            cos_pi_lower64 hgA hA0 (fun n h => hn2 ⟨2 * n + 1, by rw [h]; push_cast; ring⟩)
          have hS' : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val a + Real.pi / 2)| := by
            rw [Real.sin_add_pi_div_two]; exact hC
          have hsX : Real.sin (Real.pi * val a + Real.pi / 2) =
              Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + r) := by
            rw [hX]; push_cast
            rw [show K * Real.pi / 128 + r + m * (2 * Real.pi) + Real.pi / 2 =
              (K + 64) * Real.pi / 128 + r + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi]
          have := hok (Mathri.Cos.idx_add64 hidx) frh frl hh hl hrh0 hsX hrb hred hS'
          rwa [Real.sin_add_pi_div_two] at this
      split_ifs with hf
      · have hkf := fin_of_test hf
        rcases hk with h | ⟨-, hv⟩
        · exact absurd hkf h
        refine sgn_val _ (R := Model.roundAt fmt) (Model.roundAt_neg_nearest fmt) hx (by omega) hkf ?_
        rw [hv, hav]
      · unfold accF
        rw [hav] at hlo hhi hnsA
        exact accCallP_eval cos _ (.cons _ .nil) rfl hx
          (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo) hhi hnsA
  · obtain ⟨e, hb⟩ := ppFG_big _ _ _ hx (by omega)
    rw [e]
    cases cos
    · obtain ⟨N, hN, -⟩ := big_int hx hb
      exact absurd ⟨N, hN⟩ hns
    · obtain ⟨hf, hv⟩ := ppBig_cos hx hb
      exact acc_none_grid hf hv

/-- **The correctly rounded result off the zeros and poles**, on a table whose kernel keeps its
promise. -/
private theorem ppCRF_acc {ws : List (BitVec 64)} (hok : C64KerOK (c64FKer ws)) (cos : Bool) {x : Binary64}
    (hx : Fin64 x) (hns : ¬ pifSpecial (ppFnOf cos) (val x)) :
    Acc64 none (ppCRF ws cos x) (pifR (ppFnOf cos) (val x)) :=
  ppCRFD_acc ppDDT_ok hok.of_abs cos hx hns

/-! ## The promise -/

/-- **The correctly rounded binary64 `sinpi` and `cospi`** (axioms `Mathri.TMD.sinpi_tmd`,
`cospi_tmd`, `pix_tmd`), on any table whose kernel keeps its promise. -/
theorem ppCRFn_spec {ws : List (BitVec 64)} (hok : C64KerOK (c64FKer ws)) (cos : Bool) (name : String) :
    PiSpec64 (ppFnOf cos) (ppCRFn ws cos name).run none := by
  rw [funext (ppCRFn_run ws cos name)]
  cases cos
  · exact ⟨fun x hx hn => ppCRF_acc hok false hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_sin_int _ _ ppTinyCR_zero hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩
  · exact ⟨fun x hx hn => ppCRF_acc hok true hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_cos_half _ _ hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩

/-! ## `tanpi` -/

/-- **`RN(tan(πx)) = RN(πx)`** below `2^-60` (axiom `Mathri.TMD.pix_tmd`). -/
theorem tiny_tanpi_rn {x : Binary64} (hx : Fin64 x) (hs : |val x| < 1 / 2 ^ 60) (h0 : val x ≠ 0) :
    Model.roundAt fmt (Real.tan (Real.pi * val x)) = Model.roundAt fmt (Real.pi * val x) := by
  have key : ∀ y : Binary64, Fin64 y → 0 < val y → val y < 1 / 2 ^ 60 →
      Model.roundAt fmt (Real.tan (Real.pi * val y)) = Model.roundAt fmt (Real.pi * val y) := by
    intro y hy h1 h2
    have hb := tiny_tan (X := val y) (by rwa [abs_of_pos h1])
    have hp : 0 < Real.pi * val y := mul_pos Real.pi_pos h1
    rw [abs_of_pos hp] at hb
    refine round_eq_of_tmd64 (by positivity) (pix_tmd y hy h1 h2) (hb.trans (le_of_eq ?_))
    ring
  rcases lt_or_gt_of_ne h0 with h | h
  · have := key (-x) (neg_fin hx) (by rw [val_neg hx]; linarith)
      (by rw [val_neg hx]; rw [abs_of_neg h] at hs; exact hs)
    rw [val_neg hx, mul_neg, Real.tan_neg, Model.roundAt_neg_nearest, Model.roundAt_neg_nearest,
      neg_inj] at this
    exact this
  · exact key x hx h (by rwa [abs_of_pos h] at hs)

/-- **A correctly rounded `tan` kernel's promise** on a double-double within `ε·|r| + δ` of `r`,
its low part at most `2^-51` of the high one and `lam`: `Mathri.Tan.TanKerCROK.of_abs` at `2^-84`,
`2^-102` and `2^-135`, `Mathri.Tan.TanNfKerCROK` at `2^-76`, `2^-69` and `2^-126`. -/
def TanCRKerOKe (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (lam ε δ : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + lam →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ ε * |x - K * Real.pi / 128| + δ →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    ¬ Fin64 (ker i rh rl) ∨ (Fin64 (ker i rh rl) ∧ val (ker i rh rl) = Model.roundAt fmt (Real.tan x))

/-- The correctly rounded `tanpi` on a double-double `dd` and a kernel `ker`. -/
def ppTanCRFD (dd : Binary64 → Binary64 × Binary64) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) :
    Binary64 → Binary64 :=
  ppFG .tan (ppMainG .tan (ppRestCRK (ppKtD dd ker) .tan accFT)) (ppTinyCR false)

set_option maxHeartbeats 1000000 in
/-- **The correctly rounded `tanpi` off the zeros and poles**, on a double-double and a kernel
that keep their promises at the same `ε` and `δ`. -/
theorem ppTanCRFD_acc {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ} (hd : PPDDOKl dd lam ε δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hok : TanCRKerOKe ker lam ε δ) {x : Binary64}
    (hx : Fin64 x) (hns : ¬ pifSpecial .tan (val x)) :
    Acc64 none (ppTanCRFD dd ker x) (pifR .tan (val x)) := by
  have hfw := (fin_iff_word64 x).1 hx
  unfold ppTanCRFD
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 963 * 2 ^ 52
  · obtain ⟨e, hs⟩ := ppFG_tiny _ _ _ hx ht
    rw [e]
    have h0 : val x ≠ 0 := fun h => hns ⟨0, by rw [h]; simp⟩
    rw [ppTinyCR_sin ht]
    obtain ⟨hf, hv⟩ := tinyWord_pix hx ht hs h0
    refine ⟨hf, ?_⟩
    rw [hv]
    exact (tiny_tanpi_rn hx hs h0).symm
  by_cases hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1075 * 2 ^ 52
  · obtain ⟨e, haf, hav, hlo, hhi⟩ := ppFG_main _ _ _ hx (by omega) hm
    rw [e]
    have hnsA := pifSpecial_abs hns
    set a := absW x
    rw [← hav] at hlo hhi hnsA
    obtain ⟨hne, K, m, hidx, hft, htb, hz, hX⟩ := pp_t_in haf hlo hhi (fun n h => hnsA ⟨n, h⟩)
    obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd hft htb hz
    have hrb := pp_r_le htb
    set r := val (ppRed a).1 * Real.pi / 128 with hr
    set A := val a
    have hgA := onGrid_val haf
    have hA0 : 0 ≤ A := le_trans (two_zpow_pos _).le hlo
    have hS : 1 / 2 ^ 61 ≤ |Real.sin (Real.pi * A)| :=
      sin_pi_lower64 hgA hlo (fun n h => hnsA ⟨2 * n, by rw [h]; push_cast; ring⟩)
    have hC : 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * A)| :=
      cos_pi_lower64 hgA hA0 (fun n h => hnsA ⟨2 * n + 1, by rw [h]; push_cast; ring⟩)
    set y := Real.pi * A - m * (2 * Real.pi) with hy
    have hyr : y - K * Real.pi / 128 = r := by rw [hy, hX]; ring
    have hsy : Real.sin y = Real.sin (Real.pi * A) := by rw [hy, Real.sin_sub_int_mul_two_pi]
    have hcy : Real.cos y = Real.cos (Real.pi * A) := by rw [hy, Real.cos_sub_int_mul_two_pi]
    have hty : Real.tan y = pifR .tan A := by
      show _ = Real.tan (Real.pi * A)
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsy, hcy]
    have hk := hok (i := ppIdx (ppRed a).2) (K := K) (x := y) hidx frh frl hh hl hrh0
      (by rw [hyr]; exact hrb) (by rw [hyr]; exact hred) (by rw [hsy]; exact hS)
      (by rw [hcy]; exact hC)
    rw [hty] at hk
    unfold ppMainG
    simp only [hne, ite_false]
    unfold ppRestCRK ppKtD
    simp only
    split_ifs with hf
    · have hkf := fin_of_test hf
      rcases hk with h | ⟨-, hv⟩
      · exact absurd hkf h
      refine sgn_val _ (R := Model.roundAt fmt) (Model.roundAt_neg_nearest fmt) hx (by omega) hkf ?_
      rw [hv, hav]
    · unfold accFT
      rw [hav] at hlo hhi hnsA
      exact accCallTP_eval _ (.cons _ .nil) rfl hx
        (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo) hhi hnsA
  · obtain ⟨-, hb⟩ := ppFG_big .tan (ppMainG .tan (ppRestCRK (ppKtD dd ker) .tan accFT))
      (ppTinyCR false) hx (by omega)
    obtain ⟨N, hN, -⟩ := big_int hx hb
    exact absurd ⟨2 * N, by rw [hN]; push_cast; ring⟩ hns

/-- **The correctly rounded binary64 `tanpi`** (axioms `Mathri.TMD.tanpi_tmd`, `pix_tmd`), for a
program computing `ppTanCRFD` on a double-double and a kernel that keep their promises. -/
theorem ppTanCRFD_spec {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ} (hd : PPDDOKl dd lam ε δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hok : TanCRKerOKe ker lam ε δ) {f : Fn1D}
    (hf : f.run = ppTanCRFD dd ker) : PiSpec64 .tan f.run none := by
  rw [hf]
  exact ⟨fun x hx hn => ppTanCRFD_acc hd hok hx (fun ⟨n, h⟩ => hn n h),
    fun x hx _ hN => ppFG_tan_int _ _ ppTinyCR_zero hx hN,
    fun x hx _ hN => ppFG_tan_half _ _ hx hN,
    fun x hx => ppFG_nan _ _ _ hx⟩

/-- **The correctly rounded binary64 `tanpi`** (axioms `Mathri.TMD.tanpi_tmd`, `pix_tmd`), on any
table whose fast kernel keeps its promise. -/
theorem ppTanCRFn_spec {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true)
    (hk : C64KerPTOK (c64FKP ws)) (name : String) :
    PiSpec64 .tan (ppTanCRFn ws name).run none :=
  ppTanCRFD_spec ppDDT_ok (Mathri.Tan.TanKerCROK.of_abs (Mathri.Tan.tanKerZ_ok hk)) (funext (ppTanCRFn_run hw name))

end Mathri.Pi
