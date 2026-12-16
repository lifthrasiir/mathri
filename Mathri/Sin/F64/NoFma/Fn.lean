/-
The fast faithful binary64 `sin` without FMA (`p = 0`), as a Lean model of the program:

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-26          → x                                        (`d1_tiny`)
    otherwise            → ±kernel(k, rh, rl) of Payne–Hanek on |x|  (`nfPH_spec`, `nfKer_spec`)

There is no Cody–Waite range: its FMA-free form would need an exact `k·π/128` in several pieces,
and the Payne–Hanek reduction holds down to `2^-26` (`Mathri.Sin.d1PH_int`).
-/
module

public import Mathri.Sin.F64.Fn
public import Mathri.Sin.F64.NoFma.Kernel
public import Mathri.Sin.F64.NoFma.PHR
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel without FMA at the table entry `i mod 256`: `s0 + t`. -/
def nfKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  let r := nfKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl
  r.1 + r.2

/-- **The kernel at an index**: a reduction `rh + rl ≈ r`, `X ≡ Kπ/128 + r`, and `i ≡ K (mod 256)`
give a faithful `sin X`, within `23·2^-57·|sin X|`. -/
private theorem nfKer_spec {T : D1Tab} (hok : T.ok = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {rh rl : Binary64} {X r : ℝ} (frh : Fin64 rh)
    (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 62 * |r| + 1 / 2 ^ 125) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    Fin64 (nfKer T.ws i rh rl) ∧ |val (nfKer T.ws i rh rl) - Real.sin X| ≤ ulp (Real.sin X) ∧
      |val (nfKer T.ws i rh rl) - Real.sin X| ≤ 23 / 2 ^ 57 * |Real.sin X| := by
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, f1, f2, f3⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, hsh0, htS⟩ := hS
  obtain ⟨hCH, hCL, hch0, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, ⟨fC2, vC2⟩, ⟨fC3, vC3⟩⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  unfold nfKer
  simp only [hlen, e0, e1, e2, e3]
  simp only [add_zero] at f0 hSH hSL hsh0 htS
  have hS1 : |val (ExecFloat.Binary.ofNatBits wS1 : Binary64)| ≤ 1 / 5 := by
    rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le]
  have hS2 : |val (ExecFloat.Binary.ofNatBits wS2 : Binary64)| ≤ 1 / 64 := by
    rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le]
  have hS3 : |val (ExecFloat.Binary.ofNatBits wS3 : Binary64)| ≤ 1 / 1024 := by
    rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le]
  have hC2 : |val (ExecFloat.Binary.ofNatBits wC2 : Binary64)| ≤ 1 / 16 := by
    rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]
  have hC3 : |val (ExecFloat.Binary.ofNatBits wC3 : Binary64)| ≤ 1 / 256 := by
    rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le]
  have hMH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vMH]; push_cast; ring
  have hpc := d1_polyc hh
  have hps := d1_polys hh
  rw [← vC2, ← vC3] at hpc
  rw [← vS1, ← vS2, ← vS3] at hps
  obtain ⟨f0', f1', hk⟩ := nfK_round (εt := 1 / 2 ^ 60) (εc := 1 / 2 ^ 52) (εs := 1 / 2 ^ 52)
    fS1 fS2 fS3 fC2 fC3 fMH f0 f1 f2 f3 frh frl hS1 hS2 hS3 hC2 hC3 hMH (by norm_num) le_rfl
    (by norm_num) le_rfl hpc hps (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hSH hCH hSL hCL
    le_rfl htS htC hch0 hsh0 hh hl hrh0
  exact d1_core_of f0' f1' hk hl hX hr hred le_rfl hlow

theorem nfKer_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (nfKer T.ws) 0 (1 / 2 ^ 62) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  rw [zpow_zero, one_mul]
  exact (nfKer_spec hok hi frh frl hh hl hrh0 hX hr hred hlow).imp_right And.left

/-- **The kernel without FMA is within `23·2^-57·|sin X|`** (`1.44·2^-53`). -/
theorem nfKer_rel {T : D1Tab} (hok : T.ok = true) :
    D1KerRel (nfKer T.ws) (1 / 2 ^ 62) (23 / 2 ^ 57) :=
  fun hi frh frl hh hl hrh0 hX hr hred hlow =>
    (nfKer_spec hok hi frh frl hh hl hrh0 hX hr hred hlow).imp_right And.right

/-- The whole function, for a kernel `ker` (`D1KerOK`). -/
def nfSinG (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e50000000000000#64).toNat then x
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
    else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

set_option maxRecDepth 10000 in
/-- **The model is a `sin` within `2^p` ulps** for every kernel within `2^p` ulps that takes a
reduction within `2^-62` (`nfPH_spec` gives `2^-69`). -/
theorem nfSinG_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ}
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : SinSpec64 (nfSinG ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold nfSinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, hux, c4]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := d1_tiny this
      have hu : 0 ≤ ulp (Real.sin (val x)) := (abs_nonneg _).trans ht
      exact ⟨hx, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
    -- Payne–Hanek
    obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 997) (by norm_num) (by omega)
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfPH_spec hx hlo
    replace hl : |val (nfPHR x).2.2| ≤ 1 / 2 ^ 50 * |val (nfPHR x).2.1| + 1 / 2 ^ 70 := by
      have := abs_nonneg (val (nfPHR x).2.1); linarith
    replace hred : |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 62 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 := by
      have := abs_nonneg (|val x| - K * Real.pi / 128); linarith
    have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hlow
      · rw [Real.sin_neg, abs_neg]; exact hlow
    have hred' : |val (nfPHR x).2.1 + val (nfPHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        ε * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 :=
      hred.trans (by gcongr)
    obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (X := (|val x|))
      (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred' hlow'
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.sin_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, ← ulp_neg, show -val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
        Real.sin (val x) = -(val (ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2) -
          -Real.sin (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold nfSinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold nfSinG
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

end Mathri.NoFma
