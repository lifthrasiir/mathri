/-
The fast path of the binary64 `sin_in` and `cos_in`: the kernel of `mathri_sin_cr` before its
test (`c64FKP`), then a test that tells whether `RN(h + l)` and the sign of the rest bracket the
exact value, with no table-maker's dilemma.

With `v = h + l` within `37·2^-69·|s|` of `s` (`c64FKP_ok`), `y = RN(v)` and `D = v - y`: `h - y` is
exact (Sterbenz), so `d = RN(D)`. Past the test `|d| > |RN(h·2^-62)|`, made on the magnitude words,
`|D|` exceeds the kernel's error: `s` is nearer to `v` than `y` is (`z_near` with `K = 37·2^-69`,
`e = 2^-62`).
-/
module

public import Mathri.Sin.F64.IN.Near
public import Mathri.Sin.F64.CR.Fast
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-62`, the width of the fast path's test. -/
def wZ62 : Nat := 0x3c10000000000000

private theorem wZ62_spec : Fin64 (ExecFloat.Binary.ofNatBits wZ62 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wZ62 : Binary64) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wZ62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The kernel -/

/-- The kernel of `sin_in` at the table entry `i mod 256`: the test and the step toward zero
(`zStep`, `e = 2^-62`) on `(h, l)` from `c64FKP`. -/
def c64FKerZ (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wZ62) (c64FKP ws i rh rl).1 (c64FKP ws i rh rl).2

/-- **The promise of a kernel of `sin_in`**: on a reduction as precise as the fast path asks, a
non-finite value (the test failed) or a strict truncation of `sin X`. -/
def C64KerZOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {X r : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) →
    Real.sin X = Real.sin (K * Real.pi / 128 + r) → |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - r| ≤ 1 / 2 ^ 102 * |r| + 1 / 2 ^ 128 → 1 / 2 ^ 61 ≤ |Real.sin X| →
    ¬ Fin64 (ker i rh rl) ∨ TruncOK (ker i rh rl) (Real.sin X)

set_option maxRecDepth 10000 in
/-- **A kernel before its test that keeps `C64KerPOK` gives, with the test, `C64KerZOK`.** -/
private theorem c64FKerZ_ok_of {ws : List (BitVec 64)} (hp : C64KerPOK (c64FKP ws)) :
    C64KerZOK (c64FKerZ ws) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fh, fl, hrel, hlr⟩ := hp hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨fE, vE⟩ := wZ62_spec
  have hs1 := Real.abs_sin_le_one X
  exact zStep_ok fh fl fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrel (by linarith only [hlr, abs_nonneg (Real.sin X)]) hlow (by linarith only [hs1])

/-- **The kernel of `sin_in` keeps its promise.** -/
theorem c64FKerZ_ok {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) : C64KerZOK (c64FKerZ T.ws) :=
  c64FKerZ_ok_of (c64FKP_ok hok hcr)

set_option maxRecDepth 10000 in
/-- **The fast path of `sin_in` is a strict truncation or not finite**: `c64FastG` with a kernel
that keeps `C64KerZOK`. -/
theorem c64FastZ_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hcw : C64CWOK cw) (hk : C64KerZOK ker)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    ¬ Fin64 (c64FastG cw ker x) ∨ TruncOK (c64FastG cw ker x) (Real.sin (val x)) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  have hfw := (fin_iff_word64 x).1 hx
  have hw := toNatBits_lt64 x
  have hlow := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  unfold c64FastG
  rw [hax, c3, hux, c4]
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
  have hlow' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact hlow
    · rw [Real.sin_neg, abs_neg]; exact hlow
  have hred' : |val (d1PHR x).2.1 + val (d1PHR x).2.2 - (|val x| - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |(|val x|) - K * Real.pi / 128| + 1 / 2 ^ 128 := hred
  have hres := hk hidx frh frl hh hl hrh0 (X := (|val x|))
    (r := |val x| - K * Real.pi / 128) (by congr 1; ring) hr hred' hlow'
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ↓reduceIte]
    rw [abs_of_nonneg (hpos hs)] at hres
    exact hres
  · simp only [hs, ↓reduceIte]
    have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
    rw [hn, Real.sin_neg] at hres
    have hfn : ∀ y : Binary64, Fin64 (-y) ↔ Fin64 y := fun y => by
      unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]
    rcases hres with h | h
    · left; rwa [hfn]
    · right
      have := truncOK_neg h
      rwa [neg_neg] at this

end Mathri.Sin
