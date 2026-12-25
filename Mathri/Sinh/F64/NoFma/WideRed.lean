/-
The reduction by `log 2/512` of the FMA-free `sinh` and `cosh` on tables (`Mathri.Sinh.nfHF`), on
`|x| ≤ 620` with `S = 1.5·2^52 - 512`:

    s = RN(RN(x·INV) + S)        S + n, |n - x·512/log 2| ≤ 1/2 + 2^-29
    k = s - S                    n, exactly
    zh = x - k·L2H               exact: L2H = N/2^43 has 34 bits and |k| < 2^19
    r = RN(zh - RN(k·L2L))

`r` is the rounding of a `z` within `2^-77` of `x - n·log 2/512` (`nfRed_spec`), and the word of `s` ends
in `n - 512`. The FMA of `Mathri.Exp.quickERed` allows an `L2H` of 53 bits.
-/
module

public import Mathri.Sinh.F64.CR.HypQuickFn
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Log2
import Mathri.Sinh.F64.CR.HypQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log 2/512` with 34 bits, and the rest. -/
def wNL2H : Nat := 0x3f562e42fef80000
def wNL2L : Nat := 0x3d21cf79abc9e3b4

/-- `s`. -/
def nfRS (x : Binary64) : Binary64 := x * d64 wQInv + d64 wQSHb

/-- `r`. -/
def nfRR (x : Binary64) : Binary64 :=
  (x - (nfRS x - d64 wQSHb) * d64 wNL2H) - (nfRS x - d64 wQSHb) * d64 wNL2L

private theorem nl2 : (Fin64 (d64 wNL2H) ∧ val (d64 wNL2H) = 11908177887 / 2 ^ 43) ∧
    (Fin64 (d64 wNL2L) ∧ val (d64 wNL2L) = 1253299021052141 / 2 ^ 95) := by
  obtain ⟨a1, a2⟩ := of_decodes (w := wNL2H) (q := 11908177887 / 2 ^ 43) (by decide +kernel)
  obtain ⟨b1, b2⟩ := of_decodes (w := wNL2L) (q := 1253299021052141 / 2 ^ 95) (by decide +kernel)
  exact ⟨⟨a1, a2.trans (by push_cast; rfl)⟩, ⟨b1, b2.trans (by push_cast; rfl)⟩⟩

private theorem le_1023 {a : ℝ} (h : a ≤ 2 ^ 64) : a ≤ (2 : ℝ) ^ (1023 : ℤ) := h.trans two64_le

/-- **The reduction.** -/
theorem nfRed_spec {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 620) :
    ∃ n : ℤ, ∃ z : ℝ, |(n : ℝ)| ≤ 458001 ∧ Fin64 (nfRR x) ∧ |val (nfRR x) - z| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 97 ∧
      |z - (val x - n * (Real.log 2 / 512))| ≤ 1 / 2 ^ 77 ∧ |z| ≤ 67691 / 10 ^ 8 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 ∧
      (ExecFloat.Binary.toNatBits (nfRS x) : ℤ) % 4503599627370496 = 2251799813685248 + (-512) + n := by
  obtain ⟨f1, v1'⟩ := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
  have v1 : val (d64 wQInv) = 3248660424278399 / 4398046511104 := v1'.trans (by push_cast; rfl)
  obtain ⟨⟨fH, vH⟩, ⟨fL, vL⟩⟩ := nl2
  obtain ⟨fS, vS⟩ := wQSHb_spec
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  set X := val x with hXd
  set L := Real.log 2
  have l1' : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ L := by
    have := l1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2' : L ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := l2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1'
  have hinv : |3248660424278399 / 4398046511104 - 512 / L| ≤ 1 / 2 ^ 42 := by
    rw [abs_le]
    constructor
    · have : 512 / L ≤ 3248660424278399 / 4398046511104 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1' ⊢; linarith only [l1']
      linarith only [this]
    · have : 3248660424278399 / 4398046511104 - 1 / 2 ^ 42 ≤ 512 / L := by
        rw [le_div_iff₀ hL0]; norm_num at l2' ⊢; linarith only [l2']
      linarith only [this]
  have hC : |val (d64 wQInv)| ≤ 73867 / 100 := by rw [v1]; norm_num [abs_le]
  -- s
  obtain ⟨fp, ep, -⟩ := rn_mul hx f1 hxa hC (by norm_num)
  have ep' := weaken_η ep
  have hXC : |X * val (d64 wQInv)| ≤ 4579754 / 10 := (pm hxa hC).trans (by norm_num)
  have epa : |val (x * d64 wQInv) - X * val (d64 wQInv)| ≤ 1 / 2 ^ 33 := by
    norm_num [-abs_mul] at ep' hXC ⊢; linarith only [ep', hXC]
  have hpN : |val (x * d64 wQInv)| ≤ 458000 := by
    have := abs_le_of_sub epa; norm_num [-abs_mul] at this hXC; linarith only [this, hXC]
  have hsf : Fin64 (nfRS x) := add_fin fp fS (by
    rw [vS]; refine le_1023 ((abs_add_le _ _).trans ?_)
    refine (add_le_add hpN le_rfl).trans ?_; norm_num [abs_of_pos])
  obtain ⟨n, hn, hnp, hkf, hkv, hmod⟩ := stepS_of (N := 458000) fS vS (by norm_num) hsf
    (by unfold nfRS at hsf ⊢; rw [add_val hsf, vS]) hpN (by norm_num)
  have hn' : |(n : ℝ)| ≤ 458001 := hn.trans (by norm_num)
  -- n against X/Λ
  have hY : |(n : ℝ) - X * (512 / L)| ≤ 1 / 2 + 1 / 2 ^ 31 := by
    have h1 : |X * val (d64 wQInv) - X * (512 / L)| ≤ 620 * (1 / 2 ^ 42) := by
      rw [← mul_sub, v1]; exact pm hxa hinv
    have e : (n : ℝ) - X * (512 / L) = (n - val (x * d64 wQInv)) +
        (val (x * d64 wQInv) - X * val (d64 wQInv)) + (X * val (d64 wQInv) - X * (512 / L)) := by ring
    have a1 := abs_add_le ((n - val (x * d64 wQInv)) + (val (x * d64 wQInv) - X * val (d64 wQInv)))
      (X * val (d64 wQInv) - X * (512 / L))
    have a2 := abs_add_le (n - val (x * d64 wQInv)) (val (x * d64 wQInv) - X * val (d64 wQInv))
    rw [e]; norm_num at a1 a2 h1 hnp epa ⊢; linarith only [a1, a2, h1, hnp, epa]
  have hXe : X = L / 512 * (X * (512 / L)) := by field_simp
  have hLu : L / 512 ≤ 13538031 / 10 ^ 10 := by norm_num at l2' ⊢; linarith only [l2']
  have hzt : |X - n * (L / 512)| ≤ 676901569 / 10 ^ 12 := by
    have e : X - n * (L / 512) = -(L / 512 * (n - X * (512 / L))) := by
      rw [mul_sub, ← hXe]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < L / 512)]
    refine (mul_le_mul_of_nonneg_left hY (by positivity)).trans ?_
    norm_num at l2' ⊢; linarith only [l2']
  have hbig : n ≠ 0 → 1 / 2 ^ (10 + 1) ≤ |X| := by
    intro hn0
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 := abs_sub_abs_le_abs_sub (n : ℝ) (X * (512 / L))
    have h2 : (1 / 2 - 1 / 2 ^ 31 : ℝ) ≤ |X * (512 / L)| := by linarith only [h1, hn1, hY]
    rw [hXe, abs_mul, abs_of_pos (by positivity : 0 < L / 512)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
    norm_num at l1' ⊢; linarith only [l1']
  -- k·L2H and zh, exactly
  have hkH : |(n : ℝ) * (11908177887 / 2 ^ 43)| ≤ 2 ^ 10 := by
    refine (pm hn' (le_of_eq (abs_of_pos (by norm_num)))).trans (by norm_num)
  have g1 : OnGrid ((n : ℝ) * (11908177887 / 2 ^ 43)) := by
    have hi : |((n * 11908177887 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
      push_cast; refine (pm hn' (le_of_eq (abs_of_pos (by norm_num)))).trans (by norm_num)
    rw [← Int.cast_abs] at hi
    have := onGrid_of_int_le (n * 11908177887) (-43) (by exact_mod_cast hi) (by norm_num)
    rw [show ((n * 11908177887 : ℤ) : ℝ) * 2 ^ (-43 : ℤ) = (n : ℝ) * (11908177887 / 2 ^ 43) by
      push_cast; norm_num; ring] at this
    exact this
  have fkH : Fin64 ((nfRS x - d64 wQSHb) * d64 wNL2H) := mul_fin hkf fH (by
    rw [hkv, vH]; exact le_1023 (hkH.trans (by norm_num)))
  have vkH : val ((nfRS x - d64 wQSHb) * d64 wNL2H) = n * (11908177887 / 2 ^ 43) := by
    rw [mul_exact fkH (by rw [hkv, vH]; exact g1), hkv, vH]
  have hd : |(n : ℝ) * (L / 512 - 11908177887 / 2 ^ 43)| ≤ 458001 * (1 / 2 ^ 44) := by
    refine pm hn' ?_
    rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
  have ez : -(n : ℝ) * (((11908177887 * 2 ^ 19 : ℕ) : ℝ) / 2 ^ (10 + 52)) + X =
      X - n * (11908177887 / 2 ^ 43) := by push_cast; ring
  have hzha : |X - n * (11908177887 / 2 ^ 43)| < 1 / 2 ^ 10 := by
    rw [show X - n * (11908177887 / 2 ^ 43) =
      (X - n * (L / 512)) + n * (L / 512 - 11908177887 / 2 ^ 43) by ring]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add hzt hd)) (by norm_num)
  have fzh : Fin64 (x - (nfRS x - d64 wQSHb) * d64 wNL2H) := sub_fin hx fkH (by
    rw [vkH]; exact le_1023 (hzha.le.trans (by norm_num)))
  have vzh : val (x - (nfRS x - d64 wQSHb) * d64 wNL2H) = X - n * (11908177887 / 2 ^ 43) := by
    rw [sub_exact fzh (by
      rw [vkH, ← ez]; exact stepGrid (onGrid_val hx) n _ 10 (by norm_num) (by rw [ez]; exact hzha) hbig),
      vkH]
  -- k·L2L
  have hl : |val (d64 wNL2L)| ≤ 1 / 2 ^ 44 := by rw [vL, abs_of_pos (by norm_num)]; norm_num
  obtain ⟨fkL, ekL, -⟩ := rn_mul (A := 458001) (B := 1 / 2 ^ 44) hkf fL (by rw [hkv]; exact hn') hl (by norm_num)
  have ekL' := weaken_η ekL
  rw [hkv, vL] at ekL'
  have hkL : |(n : ℝ) * (1253299021052141 / 2 ^ 95)| ≤ 458001 * (1 / 2 ^ 44) :=
    pm hn' (by rw [← vL]; exact hl)
  -- r
  have hzz : |val (x - (nfRS x - d64 wQSHb) * d64 wNL2H) - val ((nfRS x - d64 wQSHb) * d64 wNL2L) -
      (X - n * (L / 512))| ≤ 1 / 2 ^ 77 := by
    have e : val (x - (nfRS x - d64 wQSHb) * d64 wNL2H) - val ((nfRS x - d64 wQSHb) * d64 wNL2L) -
        (X - n * (L / 512)) =
        -(val ((nfRS x - d64 wQSHb) * d64 wNL2L) - n * (1253299021052141 / 2 ^ 95)) +
        n * (L / 512 - 11908177887 / 2 ^ 43 - 1253299021052141 / 2 ^ 95) := by rw [vzh]; ring
    have h1 : |(n : ℝ) * (L / 512 - 11908177887 / 2 ^ 43 - 1253299021052141 / 2 ^ 95)| ≤
        458001 * (1 / 2 ^ 97) := by
      refine pm hn' ?_
      rw [abs_le]; norm_num at l1' l2' ⊢; constructor <;> linarith only [l1', l2']
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg]; norm_num [-abs_mul] at ekL' hkL h1 ⊢; linarith only [ekL', hkL, h1]
  have hza : |val (x - (nfRS x - d64 wQSHb) * d64 wNL2H) - val ((nfRS x - d64 wQSHb) * d64 wNL2L)| ≤
      67691 / 10 ^ 8 := by
    have := abs_le_of_sub hzz; norm_num at this hzt ⊢; linarith only [this, hzt]
  have fr : Fin64 (nfRR x) := sub_fin fzh fkL (le_1023 (hza.trans (by norm_num)))
  have er := rnd_lt 10 (by norm_num) (hza.trans (by norm_num))
  rw [← sub_val fr] at er
  exact ⟨n, _, hn', fr, er.trans (by norm_num), hzz, hza, hzt.trans (by norm_num), hmod⟩

end Mathri.Sinh
