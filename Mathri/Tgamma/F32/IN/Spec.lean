/-
`mathri_tgammaf_in` (`Mathri.Tgamma.tgInFn`) keeps its promise in every rounding mode
(`tgInFn_spec`), from the axiom `Mathri.TMD.tgammaf_cell` and the checks of `_cr` (`TgCROK`):

* an input listed among the exceptions of `_cr`: the ends of its binary64, in the cell of `Γ(x)`
  (`tail3_enclX_cellOK`), or `[z, z]` at the integers `1 … 14`, where `Γ(x) = (x - 1)!` is a
  binary32 (`tail3_enclX_exact`);
* the other inputs of the kernel's path: the ends of the kernel's binary64, in the cell of `Γ(x)`
  (`tail2_enclX_cellOK`, `tgCR_ker_cell`);
* the other paths (`off_encl`): `[M, +∞]` from `0x1.18522p5` on and for `0 < x ≤ 2^-128`,
  `[-∞, -M]` for `-2^-128 ≤ x < 0`, the cell of the constant `±2^-160` below `-42.5`, the cell of
  `(1/x)(1 ∓ 2^-30)` at `x = ±2^-e`;
* `±0`, the poles, `±∞` and NaN as the ends of `_cr` (`endsF`).
-/
module

public import Mathri.Tgamma.F32.IN.Fn
public import Mathri.Tgamma.F32.IN.Tail
public import Mathri.Tgamma.F32.CR.Spec
public import Mathri.Tgamma.Spec
import Mathri.Tgamma.F32.Core
import Mathri.Tgamma.F32.Bound
import Mathri.Tgamma.F32.Ends
import Mathri.Tgamma.F32.Path
import Mathri.Tgamma.F32.Pow2
import Mathri.Tgamma.F32.Sign
import Mathri.Real.GammaBounds
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32 EnclX tail2FM tail3FM endsW)
open Mathri.Pow (yIntW)

set_option exponentiation.threshold 2000

/-! ## The integers `1 … 14` -/

/-- `(i - 1)!` is a binary32 for `1 ≤ i ≤ 14`. -/
private theorem fac_exp : ∀ i < 15, ∃ e < 40, Nat.factorial (i - 1) % 2 ^ e = 0 ∧
    Nat.factorial (i - 1) / 2 ^ e < 2 ^ 24 := by decide +kernel

private theorem fac_grid {i : ℕ} (h2 : i ≤ 14) :
    F32.OnGrid ((Nat.factorial (i - 1) : ℕ) : ℝ) := by
  obtain ⟨e, he, h1, h3⟩ := fac_exp i (by omega)
  have hd : Nat.factorial (i - 1) = Nat.factorial (i - 1) / 2 ^ e * 2 ^ e :=
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h1)).symm
  have := F32.onGrid_of_int ((Nat.factorial (i - 1) / 2 ^ e : ℕ) : ℤ) (e : ℤ)
    (by rw [Int.abs_natCast]; exact_mod_cast h3) (by omega)
  have hr : ((Nat.factorial (i - 1) : ℕ) : ℝ) =
      ((Nat.factorial (i - 1) / 2 ^ e : ℕ) : ℝ) * 2 ^ e := by exact_mod_cast hd
  rw [hr]
  simpa only [zpow_natCast, Int.cast_natCast] using this

/-! ## The listed inputs are on the kernel's path, no special -/

/-- No exception's key is a word off the kernel's path or a pole. -/
private theorem look_none {X near : List (ℕ × ℕ)} (hX : tgExcOK X near = true) (ux : BitVec 32)
    (h : onKer ux = false ∨ (0x80000000 ≤ ux.toNat ∧ yIntW (ux &&& 0x7fffffff#32) = true)) :
    cpLook X ux = none := by
  cases hl : cpLook X ux with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hpu, -⟩ := F32.cpLook_some' hl
    have := List.all_eq_true.1 hX p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨hp32, hko⟩, -⟩ := this
    unfold keyOK at hko
    rw [hpu] at hko
    have hux : ux.toNat = p.1 := by rw [← hpu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hko
    rcases h with h | ⟨h1, h2⟩
    · rw [h] at hko; exact Bool.noConfusion hko.1
    · rcases hko.2 with h' | h'
      · omega
      · rw [h2] at h'; exact Bool.noConfusion h'

/-! ## The other paths -/

private theorem maxR_lt : F32.maxR + 2 < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The other paths**: the ends of the binary64 enclose `Γ(x)` in every mode. -/
theorem off_encl (m : Mode) (W : TgWords) {cs : List ℚ} {E : ℚ} (hP : PolyOK W cs E)
    (hE : EndsOK cs E) {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = false) :
    EnclX (tail2FM m (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).1
      (tail2FM m (coreM m W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))).2.1
      (Real.Gamma (F32.val x)) := by
  have hw := F32.bits32_lt x
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) with hux
  have hs : ux.toNat = ExecFloat.Binary.toNatBits x := F32.word32_toNat x
  have ha : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hK : ¬ KerW ux.toNat (ux &&& 0x7fffffff#32).toNat := fun h => by
    rw [(onKer_iff ux).2 h] at hk; exact Bool.noConfusion hk
  rw [core_other m W ux hK]
  have h0 : F32.val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := F32.val_word_sign x hx
  have hz : ofW ux = x := by
    show (ExecFloat.Binary.ofNatBits ux.toNat : Binary32) = x
    rw [hs, ExecFloat.Binary.ofNatBits_toNatBits]
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with had
  unfold KerW at hK
  rw [hs, ha] at hK
  have hM := maxR_lt
  by_cases c1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ wXHI ≤ a
  · -- overflow
    rw [other_huge m ux (by rw [hs]; exact c1.1) (by rw [ha]; exact c1.2), tail2_huge]
    have hp : 0 ≤ F32.val x := hs1 c1.1
    have hv := cmp_ge hx (by unfold wXHI; norm_num) c1.2
    rw [vXHI, abs_of_nonneg hp] at hv
    have := gamma_xhi hP.approx hE hv
    exact enclX_big (by linarith only [this, hM])
  by_cases c2 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ wNeg < a
  · rw [other_negTiny m ux (by rw [hs]; exact c2.1) (by rw [ha]; exact c2.2)]
    exact tail2_enclX_cellOK m (negTiny_cell hx hreg c2.1 c2.2)
  have c3 : a < wPow2 ∧ (a < 0x00200001 ∨ a % 2 ^ 23 = 0 ∨ a = 0x00400000) := by
    by_contra h; exact hK ⟨c1, c2, h⟩
  by_cases c4 : a < 0x00200001
  · rw [tail2_other_sub m ux (by rw [ha]; exact c4), hs]
    have hle := (sub128_iff hx).1 c4
    have hax : 0 < |F32.val x| := abs_pos.2 h0
    have hinv : 2 ^ 128 ≤ 1 / |F32.val x| := by
      rw [le_div_iff₀ hax]
      have := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 ^ 128 by norm_num)
      norm_num at this ⊢; linarith only [this]
    have hq : |F32.val x| ≤ 1 / 4 := hle.trans (by norm_num)
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [ite_eq_left hp, tail2_huge]
      have hxp : 0 < F32.val x := lt_of_le_of_ne (hs1 hp) (Ne.symm h0)
      rw [abs_of_pos hxp] at hinv hq
      obtain ⟨g1, -⟩ := Mathri.Real.gamma_small_pos hxp hq
      exact enclX_big (by linarith only [g1, hinv, hM])
    · rw [ite_eq_right hp, tail2_nhuge]
      have hxn : F32.val x < 0 := lt_of_le_of_ne (hs2 (by omega)) h0
      rw [abs_of_neg hxn] at hinv hq
      obtain ⟨-, g2⟩ := Mathri.Real.gamma_small_neg hxn (by linarith only [hq])
      exact enclX_nbig (by linarith only [g2, hinv, hM])
  · obtain ⟨e, he1, he2, hv⟩ := pow2_word hx c3.1 (by omega) (by
      rcases c3.2 with h | h | h
      · exact absurd h c4
      · exact Or.inl h
      · exact Or.inr h)
    rw [other_pow2 m ux (by rw [ha]; exact c3.1) (by rw [ha]; omega), hz]
    obtain ⟨n, hn⟩ := pow2_cell m hx e he1 he2 hv
    exact tail2_enclX_cellOK m hn

/-! ## Every input without a pole -/

private theorem endsIn_reg {x : Binary32} (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ))
    (r : F32.Ends32) : endsInF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) r = r := by
  obtain ⟨a, b, u⟩ := r
  cases u
  simp only [endsInF, endsF_reg hx hreg]

/-- **Every finite input without a pole**: `tgInF` encloses `Γ(x)` strictly in every mode. -/
theorem tgInF_enclX {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hreg : ∀ n : ℕ, F32.val x ≠ -(n : ℝ)) :
    EnclX (tgInF m W X x).1 (tgInF m W X x).2.1 (Real.Gamma (F32.val x)) := by
  have hw := F32.bits32_lt x
  unfold tgInF
  dsimp only
  cases hl : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := F32.cpLook_some' hl
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨hp32, hko⟩, -⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw, eq_comm] at this
    have hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = true := by
      unfold keyOK at hko
      rw [Bool.and_eq_true] at hko
      rw [← hpu]; exact hko.1
    rw [← hpz]
    rcases tgCR_exc_cell h hax hx hreg hk hpE hpx with ⟨n, hn⟩ | ⟨i, i1, i14, -, zf, hz, hG⟩
    · exact tail3_enclX_cellOK m hn
    · have hfac : (Nat.factorial (i - 1) : ℝ) ≤ 6227020800 := by
        have : Nat.factorial (i - 1) ≤ Nat.factorial 13 := Nat.factorial_le (by omega)
        have h13 : Nat.factorial 13 = 6227020800 := by decide
        exact_mod_cast h13 ▸ this
      have hfp : (0 : ℝ) < Nat.factorial (i - 1) := by exact_mod_cast Nat.factorial_pos _
      have := tail3_enclX_exact m zf
        (by rw [hz, hG, abs_of_pos hfp, F32.maxR, F32.posMax_eq]; linarith only [hfac])
        (by rw [hz, hG]; exact fac_grid i14)
      rwa [hz] at this
  | none =>
    have hnotX : ∀ p ∈ X, p.1 ≠ ExecFloat.Binary.toNatBits x := fun p hp hpx =>
      F32.cpLook_none' hl p hp (by rw [hpx])
    rw [endsIn_reg hx hreg]
    cases hk : onKer (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · exact off_encl m W h.poly h.ends hx hreg hk
    · obtain ⟨n, hn⟩ := tgCR_ker_cell h hax m hx hreg hk hnotX
      exact tail2_enclX_cellOK m hn

/-! ## `mathri_tgammaf_in` -/

/-- **`mathri_tgammaf_in` in every mode**, from the checks of `_cr` and the axiom's statement. -/
theorem tgInFn_spec {W : TgWords} {cs : List ℚ} {E : ℚ} {G : TMod} {X near : List (ℕ × ℕ)}
    (h : TgCROK W cs E G X near) (hax : Mathri.TMD.TgammafCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    TgammaSpec32In ((tgInFn W X H name).runM m) := by
  have hrun := tgInFn_runM m W (fun _ => hH) name
  have hX := h.excOK
  refine ⟨fun x hx hreg => ?_, ?_, ?_, ?_, fun x hx => ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]; exact tgInF_enclX h hax m hx hreg
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inl (by decide))]
    simp only [endsInF, endsF_zero.1]
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inl (by decide))]
    simp only [endsInF, endsF_zero.2.1]
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inl (by decide))]
    simp only [endsInF, endsF_zero.2.2.1]
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inl (onKer_nan hx))]
    exact ⟨endsF_nan hx _, endsF_nan hx _⟩
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inl (by decide))]
    simp only [endsInF]
    exact ⟨endsF_zero.2.2.2 _, endsF_zero.2.2.2 _⟩
  · rw [hrun]; unfold tgInF; dsimp only
    rw [look_none hX _ (.inr (pole_word hx hn hv))]
    exact ⟨endsF_pole hx hn hv _, endsF_pole hx hn hv _⟩

end Mathri.Tgamma
