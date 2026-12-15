/-
The CellPoly `sinhf`, `coshf` and `tanhf` are correctly rounded in every rounding mode
(`hcpF_isRound`), from the axiom `Mathri.TMD.<f>f_cell` and the checks of `HCPOK`:

* `0 < |x| < 2^-12`: `Mathri.Sinh.F32.CR.CellPoly.Tiny`;
* `2^-12 ≤ |x|` below the limit: the kernel path, `hcp_main`;
* from the limit up: `rnd(±2^200)` overflows in the mode as `sinh` and `cosh` do, and
  `±(1 - 2^-27)` lies in the cell `(1 - 2^-25, 1)` of `|tanh x|`.

What each promises in the mode `m` (`SinhSpec32RM`, `CoshSpec32RM`, `TanhSpec32RM`): on every
finite input with `F(x) ≠ 0` the rounding of `F(x)` in `m` (`F32.IsRound`, overflow included), and
the ends of the function. In round-to-nearest that is the family's promise `.cr`
(`sinhSpec32CR_of_RM`, `coshSpec32CR_of_RM`, `tanhSpec32CR_of_RM`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Main
public import Mathri.Sinh.F32.CR.CellPoly.Tiny
public import Mathri.Sinh.Spec
public import Mathri.F32.Special
public import Mathri.F32.Directed
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Grid
import Mathri.F64.ModeRound
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-! ## The promises in every mode -/

/-- What the CellPoly `sinhf` promises in the mode `m`: the rounding of `sinh x` in `m` on every
finite `x ≠ 0` (overflow included), and the ends of `sinhf`. -/
def SinhSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (Real.sinh (F32.val x)) (f x)) ∧
    f inf32 = inf32 ∧ f ninf32 = ninf32 ∧ OddEnds32 f

/-- What the CellPoly `coshf` promises in the mode `m`. -/
def CoshSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.IsRound m (Real.cosh (F32.val x)) (f x)) ∧
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
    f inf32 = inf32 ∧ f ninf32 = inf32

/-- What the CellPoly `tanhf` promises in the mode `m`. -/
def TanhSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (Real.tanh (F32.val x)) (f x)) ∧
    f inf32 = one32 ∧ f ninf32 = none32 ∧ OddEnds32 f

/-! ## From the limit up -/

private theorem maxR_lt : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem g128 (m : Mode) : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) m = 2 ^ 128 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) m

private theorem gm128 (m : Mode) : Model.roundAt F32.fmt (-(2 : ℝ) ^ 128) m = -2 ^ 128 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨-1, 128, by norm_num, by norm_num, by norm_num⟩) m

private theorem maxW : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  refine ⟨hMf, ?_⟩
  rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num

private theorem nmaxW : F32.Fin32 (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) = -F32.maxR := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
    (by decide +kernel)
  refine ⟨hMf, ?_⟩
  rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num

/-- `rnd(2^200)` overflows in the mode `m` as a `v ≥ 2^128` does. -/
theorem hcpBig_pos (m : Mode) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m v (rndM m (f64w wHBig)) := by
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt v m := g128 m ▸ Model.roundAt_mono F32.fmt hv m
  have hmax := maxR_lt
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_left (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wHBig) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wHBig]
    rw [hD]; exact maxW
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wHBig, F32.pinf]

/-- `rnd(-2^200)` overflows in the mode `m` as a `v ≤ -2^128` does. -/
theorem hcpBig_neg (m : Mode) {v : ℝ} (hv : v ≤ -2 ^ 128) :
    F32.IsRound m v (rndM m (f64w wHNBig)) := by
  have hr : Model.roundAt F32.fmt v m ≤ -2 ^ 128 := gm128 m ▸ Model.roundAt_mono F32.fmt hv m
  have hmax := maxR_lt
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_neg (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_right (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wHNBig) = ExecFloat.Binary.ofNatBits 0xff7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wHNBig]
    rw [hD]; exact nmaxW
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wHNBig, F32.ninf]

theorem hcpWSat : Fin64 (f64w wHSat) ∧ val (f64w wHSat) = 1 - 1 / 2 ^ 27 := by
  have := of_decodes (w := wHSat) (q := 1 - 1 / 2 ^ 27) (by decide +kernel); simpa using this

theorem hcpWNSat : Fin64 (f64w wHNSat) ∧ val (f64w wHNSat) = -(1 - 1 / 2 ^ 27) := by
  have := of_decodes (w := wHNSat) (q := -(1 - 1 / 2 ^ 27)) (by decide +kernel); simpa using this

/-- `tanh`, `|x| ≥ 10`: `±(1 - 2^-27)` and `tanh x` in the cell `(1 - 2^-25, 1)` of the magnitude. -/
theorem hcpBig_tanh (m : Mode) {x : Binary32} (hx : 10 ≤ |F32.val x|) (neg : Bool)
    (hneg : neg = true ↔ F32.val x < 0) :
    F32.IsRound m (Real.tanh (F32.val x))
      (rndM m (if neg then f64w wHNSat else f64w wHSat)) := by
  obtain ⟨t1, t2⟩ := Mathri.Real.tanh_ge_ten hx
  obtain ⟨-, -, g0⟩ := hcpN1_g
  have g1 : F32.g25 (hcpN1 - 1 + 1) = 1 := by
    rw [show hcpN1 - 1 + 1 = hcpN1 by unfold hcpN1; norm_num]; exact hcpN1_g.1
  have hx0 : F32.val x ≠ 0 := by
    intro h; rw [h, abs_zero] at hx; norm_num at hx
  obtain ⟨habs, hsg⟩ := hcpFunR_abs .tanh hx0
  simp only [hcpFunR, HKind.odd, true_and] at habs hsg
  obtain ⟨yf, yv⟩ : Fin64 (if neg then f64w wHNSat else f64w wHSat) ∧
      |val (if neg then f64w wHNSat else f64w wHSat)| = 1 - 1 / 2 ^ 27 ∧
      (val (if neg then f64w wHNSat else f64w wHSat) < 0 ↔ neg = true) := by
    cases neg
    · obtain ⟨f, v⟩ := hcpWSat
      simp only [Bool.false_eq_true, ite_false]
      rw [v]; exact ⟨f, by norm_num, by norm_num⟩
    · obtain ⟨f, v⟩ := hcpWNSat
      simp only [ite_true]
      rw [v]; exact ⟨f, by norm_num, by norm_num⟩
  refine F32.isRound_of_cell_signed m (hcpN1 - 1) yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; rw [h, abs_zero] at yv; norm_num at yv
  · rw [yv.2, hneg, hsg]
  · rw [yv.1, F32.maxR, F32.posMax_eq]; norm_num
  · rw [yv.1, g0]; norm_num
  · rw [yv.1, g1]; norm_num
  · rw [habs, g0]; linarith only [t1]
  · rw [habs, g1]; exact t2

/-! ## Every finite input -/

private theorem hcp_neg_iff {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    decide ((0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat) = true ↔
      F32.val x < 0 := by
  have e3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    F32.wordOf_toNat x
  have e4 : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
  rw [e3, e4, decide_eq_true_iff]
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; exact lt_of_le_of_ne (s2 (by omega)) hx0
  · intro h; by_contra hc; have := s1 (by omega); linarith only [this, h]

private theorem hcp_tiny_word {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) : |F32.val x| < 1 / 2 ^ 12 := by
  have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have hw : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
  rw [hw] at hc
  exact hc.1 h

theorem hcp_big_word {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b2d4fd) : 11719933 / 131072 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x42b2d4fd) (by norm_num)
  have hw : F32.wordAbs32 0x42b2d4fd = 11719933 / 131072 := by unfold F32.wordAbs32; norm_num
  rw [hw] at hc
  rcases Nat.lt_or_ge 0x42b2d4fd (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hc.2.2 h').le
  · exact (hc.2.1 (by omega)).ge

private theorem hcp_ten_word {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41200000) : 10 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  rw [hw] at hc
  rcases Nat.lt_or_ge 0x41200000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hc.2.2 h').le
  · exact (hc.2.1 (by omega)).ge

/-- `sinh` and `cosh` from `0x42b2d4fd` up. -/
theorem hcp_ovf {a : ℝ} (h : 11719933 / 131072 ≤ a) :
    2 ^ 128 ≤ Real.sinh a ∧ 2 ^ 128 ≤ Real.cosh a := by
  have h1 := Mathri.Real.exp_ovf_hi h
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h])
  have h3 := Real.exp_pos (-a)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith only [h1, h2, h3]

private theorem one_isRound (m : Mode) :
    F32.IsRound m 1 (ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat) := by
  obtain ⟨f, v⟩ := hcpW1
  have e : (ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat : Binary32) = rndM m (f64w wH1) := by
    cases m <;> float_decide [rndM, f64w, wH1]
  rw [e]
  exact rndM_isRound m f (by rw [v]; norm_num) (by rw [v, F32.maxR, F32.posMax_eq]; norm_num)
    (by norm_num) (by rw [v])

/-- **Every finite input** with `F(x) ≠ 0`: the program's result in the mode `m` is the rounding of
`F(x)` in `m`. -/
theorem hcpF_isRound {W : HCPWords} {kind : HKind} {c1 c2 c3 c4 c5 c6 : ℚ}
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List (ℕ × ℕ))}
    (h : HCPOK W kind c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell (hcpFunR kind) 0x39800000 (hcpLim kind) near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hF : hcpFunR kind (F32.val x) ≠ 0) :
    F32.IsRound m (hcpFunR kind (F32.val x)) (hcpF m W kind E x) := by
  have hw := F32.bits32_lt x
  have hax' := F32.ax_toNat x
  have hlim : (BitVec.ofNat 32 (hcpLim kind)).toNat = hcpLim kind := by cases kind <;> rfl
  have htiny : (BitVec.ofNat 32 wHTiny).toNat = 0x39800000 := rfl
  have hfin := F32.fin_ax hx
  rw [hax', show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  unfold hcpF
  dsimp only
  rw [hax', hlim, htiny, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left hs]
    have h1 := hcp_tiny_word hx hs
    cases kind
    · have hx0 : F32.val x ≠ 0 := fun h0 => hF (by simp [hcpFunR, h0])
      exact hcpTiny_sinh m hx hx0 h1
    · show F32.IsRound m (Real.cosh (F32.val x)) _
      unfold hcpTinyM
      by_cases hz : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = 0#32
      · rw [ite_eq_left hz]
        have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
          rw [← hax', hz]; rfl
        have hv0 := (F32.val_word_sign x hx).2.2.2 hz'
        rw [hv0, Real.cosh_zero]
        exact one_isRound m
      · rw [ite_eq_right hz]
        have hx0 : F32.val x ≠ 0 := by
          intro h0
          have : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
            intro h'; apply hz; apply BitVec.eq_of_toNat_eq; rw [hax', h']; rfl
          exact (F32.val_word_sign x hx).2.2.1 this h0
        exact hcpTiny_cosh m hx0 h1
    · have hx0 : F32.val x ≠ 0 := fun h0 => hF (by simp [hcpFunR, h0])
      exact hcpTiny_tanh m hx hx0 h1
  · rw [ite_eq_right hs]
    by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim kind
    · rw [ite_eq_left hk]
      exact hcp_main h hax m hx (by omega) hk
    · rw [ite_eq_right hk, ite_eq_left hfin]
      have hx0 : F32.val x ≠ 0 := by
        intro h0
        exact absurd ((F32.val_word_sign x hx).2.2.1 (by omega) h0) id
      have hn := hcp_neg_iff hx hx0
      unfold hcpBigM
      dsimp only
      cases kind
      · have hb := (hcp_ovf (hcp_big_word hx hk)).1
        show F32.IsRound m (Real.sinh (F32.val x)) _
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · rw [ite_eq_left (hn.2 hneg)]
          refine hcpBig_neg m ?_
          rw [abs_of_neg hneg] at hb
          have := Real.sinh_neg (F32.val x)
          linarith only [hb, this]
        · rw [ite_eq_right (fun h' => absurd (hn.1 h') (not_lt.2 hpos.le))]
          refine hcpBig_pos m ?_
          rwa [abs_of_pos hpos] at hb
      · have hb := (hcp_ovf (hcp_big_word hx hk)).2
        show F32.IsRound m (Real.cosh (F32.val x)) _
        rw [Real.cosh_abs] at hb
        exact hcpBig_pos m hb
      · show F32.IsRound m (Real.tanh (F32.val x)) _
        exact hcpBig_tanh m (hcp_ten_word hx hk) _ hn

/-! ## The non-finite inputs and the zeros -/

private theorem hcp_nan_cases {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) ≠ 0x7f800000#32 := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  refine ⟨by omega, fun h => ?_⟩
  have := congrArg BitVec.toNat h
  rw [F32.ax_toNat] at this
  rw [this] at hn
  exact absurd hn (by decide)

theorem hcpF_nan (m : Mode) (W : HCPWords) (kind : HKind) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (hcpF m W kind E x) = true := by
  obtain ⟨h1, h2⟩ := hcp_nan_cases hx
  have hlim : (BitVec.ofNat 32 (hcpLim kind)).toNat = hcpLim kind := by cases kind <;> rfl
  have hl : hcpLim kind ≤ 0x7f800000 := by cases kind <;> decide
  unfold hcpF
  dsimp only
  rw [F32.ax_toNat, hlim, show (BitVec.ofNat 32 wHTiny).toNat = 0x39800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right h1]
  unfold hcpInf
  rw [ite_eq_right h2]
  decide

theorem hcpF_inf (m : Mode) (W : HCPWords) (E : List (ℕ × ℕ)) :
    hcpF m W .sinh E inf32 = inf32 ∧ hcpF m W .sinh E ninf32 = ninf32 ∧
    hcpF m W .cosh E inf32 = inf32 ∧ hcpF m W .cosh E ninf32 = inf32 ∧
    hcpF m W .tanh E inf32 = one32 ∧ hcpF m W .tanh E ninf32 = none32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold hcpF hcpInf
    simp +decide only [F32.inf32, F32.ninf32, one32, none32, ite_true, ite_false]

/-- `±0`: the tiny path of `sinh` and `tanh` keeps `x`. -/
theorem hcpF_zero (m : Mode) (W : HCPWords) (E : List (ℕ × ℕ)) {kind : HKind} (hk : kind ≠ .cosh)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) : hcpF m W kind E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  have ht : ∀ w : ℕ, w < 2 ^ 32 → w % 2 ^ 31 = 0 →
      hcpF m W kind E (ExecFloat.Binary.ofNatBits w) =
        hcpTinyM m kind (ExecFloat.Binary.ofNatBits w) (BitVec.ofNat 32 w) := by
    intro w hw32 hw0
    have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
      F32.toNatBits_ofNatBits32 w hw32
    unfold hcpF
    dsimp only
    rw [hb, ite_eq_left]
    rw [F32.word_abs_toNat _ hw32, hw0]; decide
  cases kind
  · rcases hx' with rfl | rfl
    · rw [ht 0 (by norm_num) (by norm_num)]
      unfold hcpTinyM
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wHUp]
    · rw [ht 0x80000000 (by norm_num) (by norm_num)]
      unfold hcpTinyM
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wHUp]
  · exact absurd rfl hk
  · rcases hx' with rfl | rfl
    · rw [ht 0 (by norm_num) (by norm_num)]
      unfold hcpTinyM
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wHDn]
    · rw [ht 0x80000000 (by norm_num) (by norm_num)]
      unfold hcpTinyM
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wHDn]

/-! ## The programs -/

theorem hcpSinhFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .sinh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.sinh 0x39800000 0x42b2d4fd near) {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (name : String) (m : Mode) :
    SinhSpec32RM m ((hcpFn W .sinh E H name).runM m) := by
  rw [show (hcpFn W .sinh E H name).runM m = hcpF m W .sinh E from funext (hcpFn_runM m W .sinh hH name)]
  obtain ⟨i1, i2, -, -, -, -⟩ := hcpF_inf m W E
  refine ⟨fun x hx hx0 => ?_, i1, i2, fun x hx => hcpF_nan m W .sinh E hx,
    fun x hx h0 => hcpF_zero m W E (by decide) hx h0⟩
  have hF : Real.sinh (F32.val x) ≠ 0 := fun h' => hx0 (Real.sinh_eq_zero.1 h')
  exact hcpF_isRound h hax m hx hF

theorem hcpCoshFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .cosh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.cosh 0x39800000 0x42b2d4fd near) {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (name : String) (m : Mode) :
    CoshSpec32RM m ((hcpFn W .cosh E H name).runM m) := by
  rw [show (hcpFn W .cosh E H name).runM m = hcpF m W .cosh E from funext (hcpFn_runM m W .cosh hH name)]
  obtain ⟨-, -, i3, i4, -, -⟩ := hcpF_inf m W E
  refine ⟨fun x hx => ?_, fun x hx => hcpF_nan m W .cosh E hx, i3, i4⟩
  exact hcpF_isRound h hax m hx (Real.cosh_pos _).ne'

theorem hcpTanhFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .tanh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.tanh 0x39800000 0x41200000 near) {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (name : String) (m : Mode) :
    TanhSpec32RM m ((hcpFn W .tanh E H name).runM m) := by
  rw [show (hcpFn W .tanh E H name).runM m = hcpF m W .tanh E from funext (hcpFn_runM m W .tanh hH name)]
  obtain ⟨-, -, -, -, i5, i6⟩ := hcpF_inf m W E
  refine ⟨fun x hx hx0 => ?_, i5, i6, fun x hx => hcpF_nan m W .tanh E hx,
    fun x hx h0 => hcpF_zero m W E (by decide) hx h0⟩
  have hF : Real.tanh (F32.val x) ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h' => hx0 (Real.sinh_eq_zero.1 h')) (Real.cosh_pos _).ne'
  exact hcpF_isRound h hax m hx hF

end Mathri.Sinh
