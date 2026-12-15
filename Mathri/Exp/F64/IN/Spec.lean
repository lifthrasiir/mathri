/-
The binary64 `exp_in` of `Mathri.Exp.F64.IN.Fn` against its promise (`ExpSpec64In`), from the
promises of its kernel (`EfKerGood`) and of its accurate path (`ExpInAccSpec`).

The shell of `exp2_in` returns `[MAX, +∞]` from `1024·log 2` up, `[+0, 2^-1074]` below
`-1074·log 2`, `endsF(1, x)` for `|x| < 2^-56` (`1 = RN(e^x)` there, and `e^x - 1` has the sign of
`x`), and the main path's ends between. Below `2^-38` the tiny path's ends enclose (`tiny_encl`),
under the axiom from `2^-53` up and by `tiny_far` below; above, `exp2_in`'s main path on
`x/log 2`: its fast path from `-1021·log 2` up when its test passes, and the accurate path
otherwise (`ae64AccIn_spec`, under `Mathri.TMD.exp_in_tmd`).

The ends are strict (`Mathri.F64.EnclX`): `[1, 1]` at `x = ±0` and no binary64 at `e^x` elsewhere
in the tiny shell (`Mathri.F64.enclX_rn`), `+0` as the lower end below `-1074·log 2`
(`Mathri.Exp2.enclX_min`), beyond the largest finite value above `1024·log 2`, and on the main path
`Mathri.Exp.exp_strict`.
-/
module

public import Mathri.Exp.F64.IN.Tiny
public import Mathri.Exp.F64.IN.TMD
public import Mathri.Exp.F64.CR.AccSpec
public import Mathri.Exp.F64.CR.Spec
public import Mathri.Exp2.F64.IN.Spec
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.Exp.F64.IN.Strict
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## The ends against `log 2` -/

private theorem wordAbs_loIn : wordAbs 0x40874385446d71c3 = 6548164122079683 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_loIn' : wordAbs 0x40874385446d71c4 = 6548164122079684 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subIn : wordAbs 0x40861da04cbafe43 = 6225023806930499 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_subIn' : wordAbs 0x40861da04cbafe44 = 6225023806930500 / 2 ^ 43 := by
  unfold wordAbs; norm_num
private theorem wordAbs_t38 : wordAbs 0x3d90000000000000 = 1 / 2 ^ 38 := by unfold wordAbs; norm_num

private theorem loIn_le : (6548164122079683 : ℝ) / 2 ^ 43 ≤ 1074 * Real.log 2 := by
  have h : (6548164122079683 / 2 ^ 43 : ℚ) ≤ 1074 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]
private theorem loIn_gt : 1074 * Real.log 2 < (6548164122079684 : ℝ) / 2 ^ 43 := by
  have h : (1074 * Mathri.Real.ln2Hi : ℚ) < 6548164122079684 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]
private theorem subIn_le : (6225023806930499 : ℝ) / 2 ^ 43 ≤ 1021 * Real.log 2 := by
  have h : (6225023806930499 / 2 ^ 43 : ℚ) ≤ 1021 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_lo_le]
private theorem subIn_gt : 1021 * Real.log 2 < (6225023806930500 : ℝ) / 2 ^ 43 := by
  have h : (1021 * Mathri.Real.ln2Hi : ℚ) < 6225023806930500 / 2 ^ 43 := by
    unfold Mathri.Real.ln2Hi; norm_num
  have := (Rat.cast_lt (K := ℝ)).2 h; push_cast at this; linarith only [this, ln2_hi_ge]

private theorem c_loInE : wLoInE.toNat = 2 ^ 63 + 0x40874385446d71c3 + 1 := rfl
private theorem c_subInE : wSubInE.toNat = 2 ^ 63 + 0x40861da04cbafe43 + 1 := rfl
private theorem c_t38 : wT38.toNat = 0x3d90000000000000 := rfl

/-! ## The accurate path -/

/-- What the accurate path of `exp_in` promises, from `2^-38` up: on the word of `x`, its `c` and
its sign word give ends that enclose `e^x`. -/
def ExpInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → -1074 * Real.log 2 ≤ val x →
    val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 → 1 / 2 ^ 38 ≤ |val x| →
    Encl (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).1
      (endsF (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).1
        (accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))).2).2
      (Real.exp (val x))

/-- **The accurate path of `exp_in` encloses `e^x`**, under the strict axiom: `ie'` of
`Y = ae64Red I w` lies in `[973, 3071]`, and the ends of `a64AccInY D Y` enclose. -/
theorem ae64AccIn_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : AE64Inst I)
    (htmd : Mathri.TMD.ExpInTMD) {x : Binary64} (hx : Fin64 x) (hlo : -1074 * Real.log 2 ≤ val x)
    (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) (htiny : 1 / 2 ^ 38 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1032 ∧
      973 ≤ ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ∧
      ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ≤ 3071 ∧
      a64AccInY D (ae64Red I (ExecFloat.Binary.toNatBits x)) < 2 ^ 64 ∧
      Encl (endsF (accSplit (d64 (a64AccInY D (ae64Red I (ExecFloat.Binary.toNatBits x))))).1
          (accSplit (d64 (a64AccInY D (ae64Red I (ExecFloat.Binary.toNatBits x))))).2).1
        (endsF (accSplit (d64 (a64AccInY D (ae64Red I (ExecFloat.Binary.toNatBits x))))).1
          (accSplit (d64 (a64AccInY D (ae64Red I (ExecFloat.Binary.toNatBits x))))).2).2
        (Real.exp (val x)) := by
  have hL := Mathri.Real.log2_pos
  have hhi' : val x < 1024 * Real.log 2 := by nlinarith only [hhi, hL]
  have hlo' : -1075 * Real.log 2 < val x := by linarith only [hlo, hL]
  have ht56 : 1 / 2 ^ 56 ≤ |val x| := by linarith only [htiny]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec hI hx hlo' hhi' ht56
  set Y := ae64Red I (ExecFloat.Binary.toNatBits x)
  set X := val x / Real.log 2 with hXd
  have hX1 : -1074 ≤ X := by rw [hXd, le_div_iff₀ hL]; exact hlo
  have hX2 : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hL]; exact hhi
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hX1]
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hX2]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have hax : ∀ f : Binary64, Fin64 f → (2 : ℝ) ^ X / 2 ^ 118 < |val f - (2 : ℝ) ^ X| := by
    intro f hf
    have := htmd x hx hlo hhi' (by linarith only [htiny]) f hf
    unfold Mathri.TMD.expInB at this
    rw [ite_eq_right (not_lt.2 htiny), Mathri.Real.exp_eq_two_rpow] at this
    exact this
  rw [Mathri.Real.exp_eq_two_rpow]
  have hA := a64AccInY_spec hD hY1 hY2 hie1 hie2 hX1 (.inl hax)
  exact ⟨hE1, hE2, hie1, hie2, hA.1, hA.2.1⟩

/-! ## The shell -/

/-- **The shell of `_in` on finite inputs**, in terms of the word `ux` of `x`: `[+0, 2^-1074]` for
a negative `x` from `lo` up, `[MAX, +∞]` for a nonnegative one from `hi` up, `endsF(1, ux)` for
`|x| < 2^-56`, and the main path's ends between. -/
private theorem e64InShellG_fin (hi lo : BitVec 64) (main : Binary64 → Binary64 × BitVec 64) {x : Binary64}
    (hx : Fin64 x) (hhi : 967 * 2 ^ 52 ≤ hi.toNat) (hhi' : hi.toNat ≤ 2 ^ 63)
    (hlo : 2 ^ 63 + hi.toNat ≤ lo.toNat) :
    (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ lo.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64InShellG hi lo main x = (d64 0, d64 1)) ∨
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ hi.toNat ≤ ExecFloat.Binary.toNatBits x ∧
        e64InShellG hi lo main x = (ExecFloat.Binary.ofNatBits wMax64.toNat,
          ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) ∨
      (|val x| < 1 / 2 ^ 56 ∧
        e64InShellG hi lo main x = endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∨
      (1 / 2 ^ 56 ≤ |val x| ∧
        (ExecFloat.Binary.toNatBits x < 2 ^ 63 → ExecFloat.Binary.toNatBits x < hi.toNat) ∧
        (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x < lo.toNat) ∧
        e64InShellG hi lo main x = endsF (main x).1 (main x).2) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  unfold e64InShellG
  simp only [word64_toNat, word64_abs_toNat, c_inf, c_sign, c_tiny, hf, ite_true]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 967 * 2 ^ 52
  · have hlt := (word_cmp hx (c := 967 * 2 ^ 52) (by norm_num)).1 ht
    rw [wordAbs_tiny] at hlt
    right; right; left
    refine ⟨hlt, ?_⟩
    have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat := by omega
    simp only [ht, h1, ite_true]
  · have hge := word_ge hx (c := 967 * 2 ^ 52) (by norm_num) ht
    rw [wordAbs_tiny] at hge
    by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
    · right; right; right
      exact ⟨hge, fun h => by omega, fun h => by omega, by simp only [h1, ht, ite_true, ite_false]⟩
    · by_cases h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · right; left
        exact ⟨h2, by omega, by simp only [h1, h2, ite_true, ite_false]⟩
      · by_cases h3 : ExecFloat.Binary.toNatBits x < lo.toNat
        · right; right; right
          exact ⟨hge, fun h => absurd h h2, fun _ => h3,
            by simp only [h1, h2, h3, ht, ite_true, ite_false]⟩
        · left
          exact ⟨by omega, by omega, by simp only [h1, h2, h3, ite_false]⟩

/-- **The shell of `_in` on the non-finite inputs**, for any thresholds and main path. -/
private theorem e64InShellG_special (hi lo : BitVec 64) (main : Binary64 → Binary64 × BitVec 64) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e64InShellG hi lo main x).1 = true ∧
        ExecFloat.Binary.isNaN (e64InShellG hi lo main x).2 = true) ∧
    e64InShellG hi lo main inf64 = (inf64, inf64) ∧
    e64InShellG hi lo main ninf64 = (zero64, zero64) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hw := toNatBits_lt64 x
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      intro h
      exact hnf ((fin_iff_word64 x).2 (by omega))
    have hne : ∀ c : BitVec 64, (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
        ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold e64InShellG
    simp only [word64_abs_toNat, c_inf, hlt, hne 0x7ff0000000000000#64 (by decide),
      hne 0xfff0000000000000#64 (by decide), ite_false]
    decide
  · unfold e64InShellG inf64; simp +decide only [ite_true, ite_false]
  · unfold e64InShellG ninf64 zero64; simp +decide only [ite_true, ite_false]

private theorem hiInE_ok : 967 * 2 ^ 52 ≤ wHiE64.toNat ∧ wHiE64.toNat ≤ 2 ^ 63 := hiE_ok
private theorem loInE_ok : 2 ^ 63 + wHiE64.toNat ≤ wLoInE.toNat := by rw [c_loInE, c_hiE]; omega

/-- **The shell of `exp_in` on finite inputs.** -/
private theorem expInShell_fin (main : Binary64 → Binary64 × BitVec 64) {x : Binary64} (hx : Fin64 x) :
    (1024 * Real.log 2 ≤ val x ∧ e64InShellG wHiE64 wLoInE main x =
        (ExecFloat.Binary.ofNatBits wMax64.toNat, ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)) ∨
      (val x < -1074 * Real.log 2 ∧ e64InShellG wHiE64 wLoInE main x = (d64 0, d64 1)) ∨
      (|val x| < 1 / 2 ^ 56 ∧
        e64InShellG wHiE64 wLoInE main x = endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∨
      (-1074 * Real.log 2 ≤ val x ∧ val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 ∧ 1 / 2 ^ 56 ≤ |val x| ∧
        e64InShellG wHiE64 wLoInE main x = endsF (main x).1 (main x).2) := by
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hL := Mathri.Real.log2_pos
  rcases e64InShellG_fin wHiE64 wLoInE main hx hiInE_ok.1 hiInE_ok.2 loInE_ok with
    ⟨hn, hl, he⟩ | ⟨hp, hh, he⟩ | h | ⟨ht, hp, hn, he⟩
  · right; left
    rw [c_loInE] at hl
    have hb := word_ge hx (c := 0x40874385446d71c4) (by norm_num) (by omega)
    rw [wordAbs_loIn'] at hb
    have := (sign_word hx (by omega)).2 hn
    rw [abs_of_neg this] at hb
    exact ⟨by linarith only [hb, loIn_gt], he⟩
  · left
    rw [c_hiE] at hh
    have hb := word_ge hx (c := 0x40862e42fefa39f0) (by norm_num) (by omega)
    rw [wordAbs_hiE] at hb
    have := (sign_word hx (by omega)).1 hp
    rw [abs_of_pos this] at hb
    exact ⟨by linarith only [hb, hiE_ge], he⟩
  · right; right; left; exact h
  · right; right; right
    have h0 := word_normal ht
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := hp hs
      rw [c_hiE] at this
      have hb := word_le hx (c := 0x40862e42fefa39ef) (by norm_num) (by omega)
      rw [wordAbs_hiE'] at hb
      have hpos := (sign_word hx h0).1 hs
      rw [abs_of_pos hpos] at hb
      refine ⟨by nlinarith only [hpos, hL], by linarith only [hb, hiE_le], ht, he⟩
    · have := hn (by omega)
      rw [c_loInE] at this
      have hb := word_le hx (c := 0x40874385446d71c3) (by norm_num) (by omega)
      rw [wordAbs_loIn] at hb
      have hneg := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hneg] at hb
      refine ⟨by linarith only [hb, loIn_le], by nlinarith only [hneg, hL], ht, he⟩

/-! ## The ends of the shell -/

/-- `endsF(1, x)` encloses `e^x` strictly for `|x| < 2^-56`: `[1, 1]` at `x = ±0`. -/
private theorem encl_tinyE {x : Binary64} (hx : Fin64 x) (ht : |val x| < 1 / 2 ^ 56) :
    EnclX (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).1
      (endsF (d64 wOne64) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))).2 (Real.exp (val x)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have he : (2 : ℝ) ^ (-1074 : ℤ) ≤ |Real.exp (val x)| := by
    rw [abs_of_pos (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (val x)
    have h2 := (abs_lt.1 ht).1
    have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3]
  refine enclX_rn f1 (by rw [v1]; norm_num) (by rw [v1, roundAt_exp_tiny64 ht]) ?_ he
  rw [v1]
  refine signW_bits hx (fun h0 => by rw [h0, Real.exp_zero, sub_self]) (fun hp => ?_) (fun hn => ?_)
  · have := Real.exp_lt_exp.2 hp; rw [Real.exp_zero] at this; linarith only [this]
  · have := Real.exp_lt_exp.2 hn; rw [Real.exp_zero] at this; linarith only [this]

/-- `[MAX, +∞]` encloses `e^x` strictly from `1024·log 2` up. -/
private theorem encl_maxE {x : ℝ} (h : 1024 * Real.log 2 ≤ x) :
    EnclX (ExecFloat.Binary.ofNatBits wMax64.toNat) (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
      (Real.exp x) := by
  rw [Mathri.Real.exp_eq_two_rpow]
  exact enclX_max64 (by rw [le_div_iff₀ Mathri.Real.log2_pos]; exact h)

/-- `[+0, 2^-1074]` encloses `e^x` strictly below `-1074·log 2`. -/
private theorem encl_minE {x : ℝ} (h : x < -1074 * Real.log 2) : EnclX (d64 0) (d64 1) (Real.exp x) := by
  rw [Mathri.Real.exp_eq_two_rpow]
  exact enclX_min (by rw [div_lt_iff₀ Mathri.Real.log2_pos]; exact h)

/-! ## The main path -/

/-- The test `ux < wSubInE` is `x/log 2 ≥ -1021`. -/
private theorem wordE_subIn_iff {x : Binary64} (hx : Fin64 x) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    ExecFloat.Binary.toNatBits x < wSubInE.toNat ↔ -1021 ≤ val x / Real.log 2 := by
  have hL := Mathri.Real.log2_pos
  rw [le_div_iff₀ hL, c_subInE]
  have h0 := word_normal htiny
  have hw := toNatBits_lt64 x
  constructor
  · intro hs
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hx h0).1 hp; linarith only [this, hL]
    · have hn := (sign_word hx h0).2 (by omega)
      have hb := word_le hx (c := 0x40861da04cbafe43) (by norm_num) (by omega)
      rw [wordAbs_subIn, abs_of_neg hn] at hb; linarith only [hb, subIn_le]
  · intro hl
    by_contra hs
    have hb := word_ge hx (c := 0x40861da04cbafe44) (by norm_num) (by omega)
    have hn := (sign_word hx h0).2 (by omega)
    rw [wordAbs_subIn', abs_of_neg hn] at hb; linarith only [hb, subIn_gt, hl]

/-- Every binary64 lies farther than `2^-161` from `e^x`, for `2^-56 ≤ |x| < 2^-38`: by the axiom
from `2^-53` up, by `tiny_far` below. -/
private theorem tiny_hV (htmd : Mathri.TMD.ExpInTMD) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 / 2 ^ 56 ≤ |val x|) (h2 : |val x| < 1 / 2 ^ 38) :
    ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp (val x)| := by
  intro z hz
  rcases lt_or_ge |val x| (1 / 2 ^ 53) with h | h
  · have := tiny_far h1 h z hz; linarith only [this]
  · have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hX := abs_le.1 h2.le
    have := htmd x hx (by linarith only [hX.1, hL]) (by linarith only [hX.2, hL]) h z hz
    unfold Mathri.TMD.expInB at this
    rw [ite_eq_left h2] at this
    have he : 1 / 2 ≤ Real.exp (val x) := by
      have := Real.add_one_le_exp (val x); linarith only [this, hX.1]
    linarith only [this, he]

/-- **The main path of `exp_in` encloses `e^x`**, from `2^-56` up. -/
private theorem expInMain_spec (nf : Bool) {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : EfKerGood ker)
    (hA : ExpInAccSpec acc) (htmd : Mathri.TMD.ExpInTMD) {x : Binary64} (hx : Fin64 x)
    (hl : -1074 * Real.log 2 ≤ val x) (hX : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2)
    (ht : 1 / 2 ^ 56 ≤ |val x|) :
    Encl (endsF (expInMain nf ker acc x).1 (expInMain nf ker acc x).2).1
      (endsF (expInMain nf ker acc x).1 (expInMain nf ker acc x).2).2 (Real.exp (val x)) := by
  have hL := Mathri.Real.log2_pos
  unfold expInMain
  rw [word64_abs_toNat, c_t38]
  split_ifs with h38
  · have h2 := (word_cmp hx (c := 0x3d90000000000000) (by norm_num)).1 h38
    rw [wordAbs_t38] at h2
    exact tiny_encl nf hx ht h2 (tiny_hV htmd hx ht h2)
  · have h2 := word_ge hx (c := 0x3d90000000000000) (by norm_num) h38
    rw [wordAbs_t38] at h2
    rw [Mathri.Real.exp_eq_two_rpow]
    refine e64InMainG_spec (hK x hx (by linarith only [hl, hL]) (by nlinarith only [hX, hL]))
      (by rw [div_le_iff₀ hL]; exact hX) (wordE_subIn_iff hx ht) ?_
    rw [← Mathri.Real.exp_eq_two_rpow]
    exact hA x hx hl hX h2

/-- **`exp_in` encloses**, around any kernel that meets `EfKerGood` and an accurate path that meets
`ExpInAccSpec`, under the strict axiom. -/
private theorem expInFG_spec (nf : Bool) {ker : Ker64} {acc : BitVec 64 → Binary64} (hK : EfKerGood ker)
    (hA : ExpInAccSpec acc) (htmd : Mathri.TMD.ExpInTMD) : ExpSpec64In (expInF nf ker acc) := by
  obtain ⟨hn, hi, hni⟩ := e64InShellG_special wHiE64 wLoInE (expInMain nf ker acc)
  refine ⟨fun x hx => ?_, hn, hi, hni⟩
  unfold expInF
  rcases expInShell_fin (expInMain nf ker acc) hx with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ |
    ⟨hl, hh, ht, he⟩
  · rw [he]; exact encl_maxE h
  · rw [he]; exact encl_minE h
  · rw [he]; exact encl_tinyE hx h
  · rw [he]
    have h0 : val x ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at ht; exact absurd ht (not_le.2 (by norm_num))
    exact exp_strict hx (expInMain_spec nf hK hA htmd hx hl hh ht) ⟨h0, hl⟩

/-- **`exp_in` as a program encloses**, for an accurate path program that computes `accF`. -/
theorem expInFn_spec (nf : Bool) {ker : Ker64} {kerIR : Ker64IR}
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hK : EfKerGood ker) (hk : kerIR.Eval ker) (hacc : AccIR acc accF) (hA : ExpInAccSpec accF)
    (htmd : Mathri.TMD.ExpInTMD) (name : String) : ExpSpec64In (expInFn nf kerIR acc name).run := by
  rw [show (expInFn nf kerIR acc name).run = expInF nf ker accF from
    funext fun x => expInFn_run nf hk hacc name x]
  exact expInFG_spec nf hK hA htmd

end Mathri.Exp
