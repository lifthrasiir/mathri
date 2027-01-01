/-
`mathri_rsqrt_in` with FMA in the directed modes: a fast path, proved in every rounding mode, the kernel of `mathri_rsqrt_cr_wide`
(`CR/FastWide.lean`) and the side of its rounding error:

    r = p + tl/2                         rounded once, in the caller's mode
    ρ = tl/2 + (p - r)                   its sign tells whether r is below or above 1/√x
    lo = bits(r) - (ρ < 0),  hi = lo + 1

Where the test of `mathri_rsqrt_cr` passes on `tl`, `p + tl/2` and `1/√x` lie in one open cell of the 54-bit grid, so `r` is
one of the two binary64 next to `1/√x` whatever the mode, and `ρ` tells which (`Mathri.F64.side_encl`). Elsewhere, on
the exact results among others, `slow`, a whole `rsqrt_in`, called cold.
-/
module

public import Mathri.Rsqrt.F64.CR.FastWide
public import Mathri.Rsqrt.F64.Spec
public import Mathri.IR.ModeIn
public import Mathri.IR.Cold
import Mathri.F64.Bits
import Mathri.F64.CellSide
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `ρ`. -/
def wRho (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (d64 wHalf) (wTl m x) (ExecFloat.Binary.sub (mP m x) (wOut m x) m) m

/-- The lower word. -/
def wLo (m : Mode) (x : Binary64) : BitVec 64 := bits64 (wOut m x) - (bits64 (wRho m x) >>> 63)

/-- The model in the mode `m`. -/
def wideInF (m : Mode) (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if wRange x then
    if mOk x (wTl m x) then
      (ExecFloat.Binary.ofNatBits (wLo m x).toNat, ExecFloat.Binary.ofNatBits (wLo m x + 1#64).toNat)
    else slow x
  else slow x

/-- The program. -/
def wideInFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .note (.rem "Fast path for 2^-1022 <= x < 2^1020 in every rounding mode; else the integer program") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7fa0000000000000#64)) true)
    (.note (.rem "rsqrt(x) = sqrt(x)*(1/x): t = 1/x, s = sqrt(x), p = s*t") <|
     wideLetsIR
    -- r: [r, tl, e, p, s, t, w, x]
    (.let_ "r" (.fma64 (.f64 wHalf) (v# 0) (v# 2))
    (.note (.rem "tl near a multiple of 2^48 (rounding boundary) or tiny: cold call") <|
     .ite (.expect (mOkIR (v# 6) (v# 1)) true)
      -- lo: [lo, r, …]
      (.note (.rem "r is next to 1/sqrt(x), above it if tl/2 + (p - r) < 0") <|
       .let_ "lo" (.isub (.bits64 (v# 0))
          (.shr (.bits64 (.fma64 (.f64 wHalf) (v# 1) (.sub64 (v# 3) (v# 0)))) 63))
        (.tcons (.ofBits64 (v# 0)) (.tcons (.ofBits64 (.iadd (v# 0) (.word 1#64))) .tnil)))
      (slow.cold slowName (v# 7)))))
    (slow.cold slowName (v# 1)))⟩

theorem wideInFn_runM (m : Mode) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (wideInFn slow slowName name).runM m x = wideInF m (slow.runM m) x := by
  unfold wideInFn Fn1DI.runM wideLetsIR mOkIR Fn1DI.cold wideInF
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  by_cases h : wRange x
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    by_cases hc : mOk x (wTl m x)
    · rw [ite_eq_left hc]
      split
      · rfl
      · next hne => exact (hne hc).elim
    · rw [ite_eq_right hc]
      split
      · next he => exact (hc he).elim
      · rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-! ## The promise -/

/-- **The fast path encloses strictly** where its test passes. -/
theorem wide_encl (m : Mode) {x : Binary64} (hr : wRange x) (hc : mOk x (wTl m x)) :
    EnclX (ExecFloat.Binary.ofNatBits (wLo m x).toNat) (ExecFloat.Binary.ofNatBits (wLo m x + 1#64).toNat)
      (rsqrtR (val x)) := by
  have R := wRange_spec hr
  obtain ⟨fp, ft, e1, e2, e3⟩ := wide_err m R
  obtain ⟨c, c1, c2, c3, c4⟩ := cells_of_err (k := 1) R zero_le_one le_rfl fp ft (by rw [zpow_one]; ring) e1 e2 e3 hc
  obtain ⟨y1, y2⟩ := R.y
  obtain ⟨fh, vh⟩ : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
    have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have d0 := two_zpow_pos (-998)
  generalize rsqrtR (val x) = y at *
  have y0 : 0 < y := (two_zpow_pos _).trans_le y1
  have big : (4 : ℝ) * 2 ^ (511 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have e3' := abs_le.1 e3
  -- `r`
  have eh : val (d64 wHalf) * val (wTl m x) + val (mP m x) = val (mP m x) + val (wTl m x) / 2 := by rw [vh]; ring
  obtain ⟨fr, vr⟩ := fmaM_val m fh ft fp (by
    rw [eh, abs_le]; constructor <;> linarith only [e1'.1, e1'.2, y0, y2, big])
  rw [eh] at vr
  change Fin64 (wOut m x) at fr
  change val (wOut m x) = _ at vr
  have er := roundAtM_relErr m (z := val (mP m x) + val (wTl m x) / 2) (by
    rw [abs_of_pos (by linarith only [e1'.1, y0])]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * 2 ^ (-510 : ℤ) := by norm_num
    refine this.trans ((mul_le_mul_of_nonneg_left y1 (by norm_num)).trans ?_)
    linarith only [e1'.1, y0])
  rw [← vr, abs_of_pos (by linarith only [e1'.1, y0] : 0 < val (mP m x) + val (wTl m x) / 2),
    show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at er
  have er' := abs_le.1 er
  -- `p - r` is exact
  obtain ⟨fs, vs⟩ := subM_exact m fp fr (by rw [abs_le]; constructor <;>
      linarith only [er'.1, er'.2, e1'.1, e1'.2, e2'.1, e2'.2, y0, y2, big]) (by
    rw [← sterbenz (onGrid_val fp) (onGrid_val fr)
      (by linarith only [er'.1, er'.2, e1'.1, e1'.2, e3'.1, e3'.2, y0])
      (by linarith only [er'.1, er'.2, e1'.1, e1'.2, e3'.1, e3'.2, y0])]
    exact onGrid_roundAt _)
  -- `ρ`
  have eρ : val (d64 wHalf) * val (wTl m x) + val (ExecFloat.Binary.sub (mP m x) (wOut m x) m) =
      val (mP m x) + val (wTl m x) / 2 - val (wOut m x) := by rw [vh, vs]; ring
  obtain ⟨fρ, vρ⟩ := fmaM_val m fh ft fs (by
    rw [eρ, abs_le]; constructor <;> linarith only [er'.1, er'.2, e1'.1, e1'.2, y0, y2, big])
  rw [eρ] at vρ
  change Fin64 (wRho m x) at fρ
  change val (wRho m x) = _ at vρ
  -- its sign: the distance of `p + tl/2` to the ends of its cell
  have gd : OnGrid ((2 : ℝ) ^ (-998 : ℤ)) := ⟨1, -998, by norm_num, by norm_num, by norm_num⟩
  have gb : OnGrid ((2 : ℝ) ^ (1000 : ℤ)) := ⟨1, 1000, by norm_num, by norm_num, by norm_num⟩
  have small : |val (mP m x) + val (wTl m x) / 2 - val (wOut m x)| ≤ 2 ^ (1000 : ℤ) := by
    have : (4 : ℝ) * 2 ^ (511 : ℤ) ≤ 2 ^ (1000 : ℤ) := by norm_num
    rw [abs_le]; constructor <;> linarith only [er'.1, er'.2, e1'.1, e1'.2, y0, y2, this]
  have z1 : g54 c < val (mP m x) + val (wTl m x) / 2 := by linarith only [c1, d0]
  have z2 : val (mP m x) + val (wTl m x) / 2 < g54 (c + 1) := by linarith only [c2, d0]
  have far : (2 : ℝ) ^ (-998 : ℤ) ≤ val (mP m x) + val (wTl m x) / 2 - val (wOut m x) ∨
      val (mP m x) + val (wTl m x) / 2 - val (wOut m x) ≤ -(2 : ℝ) ^ (-998 : ℤ) := by
    obtain ⟨o1, -, o3⟩ := g54_order c
    have e := vr.trans (roundAt_cell m c z1 z2)
    have sel : cellSel m c = c - c % 2 ∨ cellSel m c = c - c % 2 + 2 := by
      unfold cellSel; cases m <;> dsimp only <;> omega
    rcases sel with h | h <;> rw [h] at e
    · exact .inl (by linarith only [e, o1, c1])
    · exact .inr (by linarith only [e, o3, c2])
  have k1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ y := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans y1
  have k1000' : y ≤ (2 : ℝ) ^ (1000 : ℤ) := y2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine side_encl m z1 z2 c3 c4 k1000 k1000' fr vr fρ (fun h => ?_) (fun h => ?_)
  · have := (roundAtM_between m gd gb (far.resolve_right (by linarith only [h, d0])) (abs_le.1 small).2).1
    rw [vρ]; linarith only [this, d0]
  · have := (roundAtM_between m (onGrid_neg gb) (onGrid_neg gd) (abs_le.1 small).1
      (far.resolve_left (by linarith only [h, d0]))).2
    rw [vρ]; linarith only [this, d0]

/-- **The program encloses strictly** in the mode `m`, given a slow path that does. -/
theorem wideInFn_spec (m : Mode) {slow : Fn1DI} (hS : RsqrtSpec64In (slow.runM m)) (slowName name : String) :
    RsqrtSpec64In ((wideInFn slow slowName name).runM m) := by
  rw [show (wideInFn slow slowName name).runM m = wideInF m (slow.runM m) from
    funext (wideInFn_runM m slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have off : ∀ {x : Binary64}, (Fin64 x → ¬ 0 < val x) → wideInF m (slow.runM m) x = slow.runM m x := fun {x} hn => by
    unfold wideInF
    rw [ite_eq_right fun h => hn (wRange_spec h).fin ((two_zpow_pos _).trans_le (wRange_spec h).lo)]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · unfold wideInF
    split_ifs with hr hc
    · exact wide_encl m hr hc
    · exact hin x hx hpos
    · exact hin x hx hpos
  · rw [off (fun _ => by rw [zero64_spec.2]; exact lt_irrefl _)]; exact e1
  · rw [off (fun f => not_lt.2 ((val_word_sign nzero64 f).2.1 (by unfold nzero64; decide)))]; exact e2
  · rw [off (fun f => absurd f (by unfold inf64 Fin64; decide))]; exact e3
  · rw [off (fun _ => not_lt.2 hneg.le)]; exact e4 x hx hneg
  · rw [off (fun f => absurd f (by unfold ninf64 Fin64; decide))]; exact e5
  · rw [off (fun f => absurd f (sp64_nan_not_fin hx))]; exact e6 x hx

end Mathri.Rsqrt.F64
