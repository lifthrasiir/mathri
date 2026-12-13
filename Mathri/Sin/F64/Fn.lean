/-
The faithful binary64 `sin` (`p = 0`), assembled, as a Lean model of the program:

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-26          → x                                   (`d1_tiny`)
    |x| < 2^30           → kernel(k, rh, rl) of Cody–Waite      (`d1CW_spec`)
    otherwise            → ±kernel(k, rh, rl) of Payne–Hanek on |x|  (`d1PH_spec`)

The binades and the sign are read off the word (`Mathri.F64.abs_lt_of_word`, `le_abs_of_word`).
The kernel at index `k` takes the table words `4(k mod 256) .. 4(k mod 256) + 3` (`d1Ker_spec`).
-/
module

public import Mathri.Sin.F64.Core
public import Mathri.Sin.F64.Table
public import Mathri.Sin.F64.Poly
public import Mathri.F64.Word
public import Mathri.Sin.F64.PHR
public import Mathri.Sin.Spec

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel's coefficients as words. -/
def wS1 : Nat := 0xbfc5555555555555
def wS2 : Nat := 0x3f81111111111111
def wS3 : Nat := 0xbf2a01a01a01a01a
def wC2 : Nat := 0x3fa5555555555555
def wC3 : Nat := 0xbf56c16c16c16c17

set_option maxRecDepth 10000 in
theorem d1_coeffs :
    (Fin64 (ExecFloat.Binary.ofNatBits wS1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wS1 : Binary64) = d1S1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wS2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wS2 : Binary64) = d1S2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wS3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wS3 : Binary64) = d1S3) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wC2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC2 : Binary64) = d1C2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wC3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC3 : Binary64) = d1C3) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

/-- The kernel at the table entry `i mod 256`: `s0 + t`. -/
def d1Ker (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  let r := d1KS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wNH)
    (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl
  r.1 + r.2

private theorem idx4 (i : BitVec 32) (c : ℕ) (hc : c < 4) :
    ((i <<< 2) + BitVec.ofNat 32 c).toNat % 1024 = 4 * (i.toNat % 256) + c := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have := i.isLt
  omega

/-- **The kernel at an index**: a reduction `rh + rl ≈ r`, `X ≡ Kπ/128 + r`, and `i ≡ K (mod 256)`
give a faithful `sin X`, within `23·2^-57·|sin X|`. -/
private theorem d1Ker_spec {T : D1Tab} (hok : T.ok = true) {i : BitVec 32} {K : ℤ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) {rh rl : Binary64} {X r : ℝ} (frh : Fin64 rh)
    (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hX : Real.sin X = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - r| ≤ 1 / 2 ^ 62 * |r| + 1 / 2 ^ 125) (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    Fin64 (d1Ker T.ws i rh rl) ∧ |val (d1Ker T.ws i rh rl) - Real.sin X| ≤ ulp (Real.sin X) ∧
      |val (d1Ker T.ws i rh rl) - Real.sin X| ≤ 23 / 2 ^ 57 * |Real.sin X| := by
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
  have e0 := idx4 i 0 (by norm_num)
  have e1 := idx4 i 1 (by norm_num)
  have e2 := idx4 i 2 (by norm_num)
  have e3 := idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  unfold d1Ker
  simp only [hlen, e0, e1, e2, e3]
  simp only [add_zero] at f0 hSH hSL hsh0 htS
  refine d1_core (k := K) (εt := 1 / 2 ^ 60) (εc := 1 / 2 ^ 52) (εs := 1 / 2 ^ 52) fS1 fS2 fS3 fC2 fC3
    fMH f0 f1 f2 f3 frh frl ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) le_rfl (by norm_num) le_rfl ?_ ?_ hSH hCH
    hSL hCL le_rfl htS htC hch0 hsh0 hh hl hrh0 hX hr hred le_rfl hlow
  · rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le]
  · rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le]
  · rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le]
  · rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le]
  · rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le]
  · rw [vMH]; push_cast; ring
  · rw [vC2, vC3]; exact d1_polyc hh
  · rw [vS1, vS2, vS3]; exact d1_polys hh

/-- **A kernel's promise**: at the index `i ≡ K (mod 256)`, from a reduction `rh + rl ≈ r` within
`ε·|r| + 2^-125`, with `X ≡ Kπ/128 + r` as `D1CWOK` and `d1PH_spec` give it, a finite result within
`2^p` ulps of `sin X`. Every kernel of this family plugs into `d1SinG` through it. -/
def D1KerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) (ε : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ ε * |r| + 1 / 2 ^ 125 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - Real.sin X| ≤ 2 ^ p * ulp (Real.sin X)

/-- **A kernel's relative promise**: as `D1KerOK`, within `E·|sin X|`. It is what `tan`, which
divides two kernels, needs. -/
def D1KerRel (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (ε E : ℝ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ ε * |r| + 1 / 2 ^ 125 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - Real.sin X| ≤ E * |Real.sin X|

/-- **A Cody–Waite reduction's promise** on `2^-27 ≤ |x| < 2^30`: the index word, and `(rh, rl)`
within `ε·|r| + 2^-125` of `r = x - Kπ/128`, with the facts `D1KerOK` asks of them. -/
def D1CWOK (cw : Binary64 → Binary64 × Binary64 × Binary64) (ε : ℝ) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 30 →
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (cw x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (cw x).2.1 ∧ Fin64 (cw x).2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (cw x).2.1| ≤ 1 / 80 ∧
      |val (cw x).2.2| ≤ 1 / 2 ^ 50 * |val (cw x).2.1| + 1 / 2 ^ 70 ∧
      (val (cw x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (cw x).2.1|) ∧
      |val (cw x).2.1 + val (cw x).2.2 - (val x - K * Real.pi / 128)| ≤
        ε * |val x - K * Real.pi / 128| + 1 / 2 ^ 125

set_option maxRecDepth 10000 in
theorem d1CW_ok : D1CWOK d1CWF (1 / 2 ^ 62) := fun {x} hx hlo hhi => by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := d1CW_spec hx hlo hhi
  have := abs_nonneg (val (d1CWF x).2.1)
  have := abs_nonneg (val x - K * Real.pi / 128)
  exact ⟨K, h1, h2, h3, h4, h5, by linarith, h7, by linarith⟩

theorem d1CW5_ok : D1CWOK d1CWF5 (1 / 2 ^ 52) := fun hx hlo hhi => by
  obtain ⟨K, h1, h2, -, h4, h5, -, h7, -, h9, h10, h11⟩ := d1CW_spec hx hlo hhi
  exact ⟨K, h1, h2, h9, h4, h5, h10, h7, h11⟩

theorem d1Ker_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  rw [zpow_zero, one_mul]
  obtain ⟨f, h, -⟩ := d1Ker_spec hok hi frh frl hh hl hrh0 hX hr hred hlow
  exact ⟨f, h⟩

theorem d1Ker_rel {T : D1Tab} (hok : T.ok = true) : D1KerRel (d1Ker T.ws) (1 / 2 ^ 62) (23 / 2 ^ 57) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨f, -, h⟩ := d1Ker_spec hok hi frh frl hh hl hrh0 hX hr hred hlow
  exact ⟨f, h⟩

/-- The word index of entry `i mod 256`'s component `c` in a table of 1024 words. -/
theorem d1_idx4 (i : BitVec 32) (c : ℕ) (hc : c < 4) :
    ((i <<< 2) + BitVec.ofNat 32 c).toNat % 1024 = 4 * (i.toNat % 256) + c := idx4 i c hc

/-- `x` itself is faithful for `|x| < 2^-26`. -/
theorem d1_tiny {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |x - Real.sin x| ≤ ulp (Real.sin x) := by
  have ha := abs_nonneg x
  have hs : |Real.sin x - x| ≤ |x| ^ 3 / 5 := by
    have h := Real.sin_bound (x := x) (by linarith)
    have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h6 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [h6]
    have h4 : |x| ^ 5 / 100 ≤ |x| ^ 3 / 30 := by
      have : |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      rw [this]
      have : 0 ≤ |x| ^ 3 := by positivity
      have : |x| ^ 2 ≤ 1 := by
        have : |x| ≤ 1 := by linarith
        nlinarith [abs_nonneg x]
      nlinarith
    linarith
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul hx.le hx.le ha (by positivity)
    nlinarith
  have h3 : |x| ^ 3 / 5 ≤ |x| * (1 / 2 ^ 52 / 5) := by
    have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [this, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) ha
  have hsin : |x| - |x| ^ 3 / 5 ≤ |Real.sin x| := by
    have := abs_sub_abs_le_abs_sub x (Real.sin x)
    rw [abs_sub_comm] at hs
    linarith
  have hu := ulp_ge (Real.sin x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_sub_comm]
  nlinarith

/-- The whole function, for a Cody–Waite reduction `cw` (`D1CWOK`) and a kernel `ker` (`D1KerOK`). -/
def d1SinG (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x3e50000000000000#64).toNat then x
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (0x41d0000000000000#64).toNat then
      ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32)
        (cw x).2.1 (cw x).2.2
    else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then
      ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
    else -ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The faithful function of a table. -/
def d1SinF (ws : List (BitVec 64)) : Binary64 → Binary64 := d1SinG d1CWF (d1Ker ws)

set_option maxRecDepth 10000 in
/-- **The model is a `sin` within `2^p` ulps** for every kernel within `2^p` ulps, from a
reduction at least as precise as the kernel asks (Payne–Hanek gives `2^-62`). -/
theorem d1SinG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} {ε : ℝ} (hcw : D1CWOK cw ε)
    (hk : D1KerOK ker p ε) (hε : 1 / 2 ^ 62 ≤ ε) (hp : 0 ≤ p) : SinSpec64 (d1SinG cw ker) p := by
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
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold d1SinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3, hux, c4]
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
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [e30] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx (le_trans (by norm_num) hlo) hhi
      refine hk (K := K) ?_ frh frl hh hl hrh0 (r := val x - K * Real.pi / 128)
        (by congr 1; ring) hr hred hlow
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := toNatBits_lt64 (cw x).1
      omega
    -- Payne–Hanek
    simp only [hc, ↓reduceIte]
    obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hlo30
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
    replace hl : |val (d1PHR x).2.2| ≤ 1 / 2 ^ 50 * |val (d1PHR x).2.1| + 1 / 2 ^ 70 := by
      have := abs_nonneg (val (d1PHR x).2.1); linarith
    replace hred : |val (d1PHR x).2.1 + val (d1PHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
        1 / 2 ^ 62 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 125 := by
      have := abs_nonneg (|val x| - K * Real.pi / 128); linarith
    have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hlow
      · rw [Real.sin_neg, abs_neg]; exact hlow
    have hred' : |val (d1PHR x).2.1 + val (d1PHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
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
      rw [val_neg hf, ← ulp_neg, show -val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
        Real.sin (val x) = -(val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
          -Real.sin (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold d1SinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold d1SinG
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

/-- **The model is a faithful `sin`.** -/
private theorem d1SinF_spec {T : D1Tab} (hok : T.ok = true) : SinSpec64 (d1SinF T.ws) 0 :=
  d1SinG_spec d1CW_ok (d1Ker_ok hok) le_rfl le_rfl

end Mathri.Sin
