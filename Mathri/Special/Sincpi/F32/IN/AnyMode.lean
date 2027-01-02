/-
`mathri_sincpif_in` outside round-to-nearest (`Mathri.TryIn`): ends in the caller's rounding mode, cut from
a binary64 quotient (`Mathri.F32.cutFn`), right or NaN. With `a = |x|`:

    2^-14 ≤ a < 2^23    the ends around `sin(πa)/(πa)` in binary64, NaN near a binary32 (the integers too)
    a < 2^-14           [1⁻, 1] ([1, 1] at ±0)
    2^23 ≤ a < ∞        [+0, +0]
    otherwise           [NaN, NaN]

The sine of the program without FMA (`fn`) is that of `mathri_sincpif_p0_any`, within `2^-39`; that of the
program with FMA (`fnFma`) is the row kernel of `sinpif` at `a - k/64`, `k = rint(64a)`, within `2^-46`.
-/
module

public import Mathri.Special.Sincpi.Promise
public import Mathri.Special.Sincpi.F32.P0.Any
public import Mathri.Special.F32.CutExc
public import Mathri.Sin.F32.AnyMode.Row
public import Mathri.Promise.TryIn
import Mathri.Special.Sincpi.F32.CR.Fn
import Mathri.Special.F32.WideCR
import Mathri.Pi.F32.Mod1.Words
import Mathri.IR.RenameMode
import Mathri.Sin.F32.P0.AnyKer
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Rint
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EndsX

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.IN.AnyMode

open Mathri.IR Mathri.IR.Prim Mathri.F64 Mathri.Sin.Row FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutFn cutF endsW endsWIR)
open Mathri.Special.Sincpi.F32.P0.Any (quotWith quotM sinV)

/-- The range of the kernel. -/
def R : Mathri.FastM.Range := ⟨0x38800000, 0x4b000000, 0⟩

private theorem R_ok : R.ok := by unfold Mathri.FastM.Range.ok R; norm_num

/-! ## Outside the range of the kernel -/

/-- Constant ends for the tiny and the integer arguments, `[ux, x]`. -/
def els : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x38800000#32))
    (.note (.rem "|x| < 2^-14.") <|
      .ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
        (endsWIR 0x3f7fffff#32 0x3f800000#32))
    (.note (.rem "From 2^23 on x is an integer.") <|
      .ite (.ult (.isub (v# 0) (.word 0x4b000000#32)) (.word 0x34800000#32)) (endsWIR 0#32 0#32)
        nanEndsIR))

/-- The model of `els`. -/
def elsF (x : Binary32) : Binary32 × Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if ax.toNat < (0x38800000#32).toNat then
    if ax.toNat < (1#32).toNat then
      (ExecFloat.Binary.ofNatBits 0x3f800000, ExecFloat.Binary.ofNatBits 0x3f800000)
    else (ExecFloat.Binary.ofNatBits 0x3f7fffff, ExecFloat.Binary.ofNatBits 0x3f800000)
  else if (ax - 0x4b000000#32).toNat < (0x34800000#32).toNat then
    (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0)
  else nanEnds

private theorem els_evalM (m : Mode) (x : Binary32) :
    els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      ((elsF x).1, (elsF x).2, ()) := by
  unfold els elsF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, endsWIR, Mathri.F32.nanEndsIR_evalM]
  split_ifs <;> rfl

private theorem els_spec (x : Binary32) : NaNOr (fun _ => True) sincpiR x (elsF x) := by
  have hax := F32.ax_toNat x
  have hb := F32.bits32_lt x
  unfold elsF
  dsimp only
  rw [hax, show (0x38800000#32).toNat = 0x38800000 from rfl, show (1#32).toNat = 1 from rfl,
    BitVec.toNat_sub, hax, show (0x4b000000#32).toNat = 0x4b000000 from rfl,
    show (0x34800000#32).toNat = 0x34800000 from rfl]
  split_ifs with h1 h2 h3
  · have hx : F32.Fin32 x := F32.fin_of_magword (h1.trans (by norm_num))
    have h0 : F32.val x = 0 := by
      exact (F32.val_word_sign x hx).2.2.2 (by omega)
    obtain ⟨o1, o2⟩ := F32.one_spec
    have := F32.enclX_self o1
    refine Or.inr ⟨hx, trivial, ?_⟩
    rwa [o2, show (1 : ℝ) = sincpiR (F32.val x) by
      rw [h0]; unfold sincpiR; rw [mul_zero, Real.sinc_zero]] at this
  · have hx : F32.Fin32 x := F32.fin_of_magword (h1.trans (by norm_num))
    have h0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
    have h := (CR.side hx).1 h1
    refine Or.inr ⟨hx, trivial, F32.enclX_one_lo (CR.near_one h) ?_⟩
    have hp : 0 < Real.pi * |F32.val x| := mul_pos Real.pi_pos (abs_pos.2 h0)
    rw [← CR.sincpiR_abs]
    unfold sincpiR
    rw [Real.sinc_of_ne_zero hp.ne', div_lt_one hp]
    exact Real.sin_lt hp
  · have hw : 0x4b000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by omega
    have hx : F32.Fin32 x := F32.fin_of_magword hw.2
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx (c := 0x4b000000) (by norm_num)
    have e : F32.wordAbs32 0x4b000000 = 2 ^ 23 := by unfold F32.wordAbs32; norm_num
    rw [e] at c2 c3
    have h23 : 2 ^ 23 ≤ |F32.val x| := by
      rcases hw.1.eq_or_lt with h | h
      · exact (c2 h.symm).ge
      · exact (c3 h).le
    have hF : sincpiR (F32.val x) = 0 := by
      obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 23 (by exact_mod_cast h23)
      have h0 : F32.val x ≠ 0 := by
        intro c; rw [c, abs_zero] at h23; norm_num at h23
      have hk' : F32.val x = k := by rw [hk]; norm_num
      rw [sincpiR, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0), hk', mul_comm,
        Real.sin_int_mul_pi, zero_div]
    obtain ⟨z1, z2⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    have := F32.enclX_self z1
    rw [z2, Rat.cast_zero] at this
    exact Or.inr ⟨hx, trivial, by rw [hF]; exact this⟩
  · exact Mathri.F32.nanOr_nan _ _ _

/-! ## The quotient -/

/-- `N/D` for `S/P` with relative errors `e` and `d` of the two. -/
private theorem quot_close {N D S P e d : ℝ} (hP : 0 < P) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hd1 : d ≤ 1 / 4) (hN : |N - S| ≤ e * |S|) (hD : |D - P| ≤ d * P) :
    D ≠ 0 ∧ |N / D - S / P| ≤ (e + d) / (1 - d) * |S / P| := by
  have h1 : (1 - d) * P ≤ D := by
    have := (abs_le.1 hD).1; linarith only [this]
  have h2 : 0 < (1 - d) * P := mul_pos (by linarith only [hd1]) hP
  have hD0 : 0 < D := h2.trans_le h1
  refine ⟨hD0.ne', ?_⟩
  set F := S / P with hF
  have hS : S = F * P := by rw [hF]; field_simp
  have key : |N - F * D| ≤ (e + d) * |F| * P := by
    have e1 : N - F * D = (N - S) - F * (D - P) := by rw [hS]; ring
    have e2 : |S| = |F| * P := by rw [hS, abs_mul, abs_of_pos hP]
    have h3 : |F * (D - P)| ≤ |F| * (d * P) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
    rw [e1]
    refine (abs_sub _ _).trans ?_
    rw [e2] at hN
    linarith only [hN, h3]
  have e3 : N / D - F = (N - F * D) / D := by field_simp
  have e4 : (e + d) / (1 - d) * |F| * D = (e + d) * |F| * D / (1 - d) := by ring
  rw [e3, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, e4, le_div_iff₀ (by linarith only [hd1])]
  have h4 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (add_nonneg he hd) (abs_nonneg F))
  have h5 := mul_le_mul_of_nonneg_right key (by linarith only [hd1] : (0 : ℝ) ≤ 1 - d)
  linarith only [h4, h5]

/-- The quotient rounded in any mode, within `ε` of `sincpi a`. -/
private theorem quot_spec (m : Mode) {N D : Binary64} {v e ε : ℝ} (fN : Fin64 N) (fD : Fin64 D)
    (hv : 1 / 2 ^ 14 ≤ v) (hv2 : v < 2 ^ 23) (he : 0 ≤ e) (he1 : e ≤ 1 / 2 ^ 20)
    (hN : |val N - Real.sin (Real.pi * v)| ≤ e * |Real.sin (Real.pi * v)|)
    (hD : |val D - Real.pi * v| ≤ 1 / 2 ^ 48 * |Real.pi * v|)
    (hdist : 1 / 2 ^ 39 ≤ |Real.sin (Real.pi * v)|)
    (hε : e + 1 / 2 ^ 47 ≤ ε) :
    (2 : ℝ) ^ (-120 : ℤ) ≤ |sincpiR v| ∧ |sincpiR v| ≤ 2 ^ (127 : ℤ) ∧
      Fin64 (ExecFloat.Binary.div N D m) ∧
      |val (ExecFloat.Binary.div N D m) - sincpiR v| ≤ ε * |sincpiR v| := by
  have h0 : 0 ≤ v := le_trans (by positivity) hv
  have hpi := Real.pi_pos
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have hP : 0 < Real.pi * v := mul_pos hpi (lt_of_lt_of_le (by positivity) hv)
  have hdef : sincpiR v = Real.sin (Real.pi * v) / (Real.pi * v) :=
    Real.sinc_of_ne_zero hP.ne'
  have hv1 : |sincpiR v| ≤ 1 := Real.abs_sinc_le_one _
  have hb : Real.pi * v ≤ 2 ^ 25 := by
    have := mul_le_mul hπ4 hv2.le h0 (by norm_num)
    exact this.trans (by norm_num)
  have hlo : 1 / 2 ^ 64 ≤ |sincpiR v| := by
    rw [hdef, abs_div, abs_of_pos hP, le_div_iff₀ hP]
    refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) (le_trans ?_ hdist)
    norm_num
  rw [abs_of_pos hP] at hD
  obtain ⟨hD0, hq⟩ := quot_close hP he (by positivity) (by norm_num) hN hD
  rw [← hdef] at hq
  set F := sincpiR v
  set q := val N / val D
  have hF0 := abs_nonneg F
  have hq1 : (e + 1 / 2 ^ 48) / (1 - 1 / 2 ^ 48) ≤ e + 1 / 2 ^ 47 - 1 / 2 ^ 50 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [he1, he]
  have hq' : |q - F| ≤ (e + 1 / 2 ^ 47 - 1 / 2 ^ 50) * |F| :=
    hq.trans (mul_le_mul_of_nonneg_right hq1 hF0)
  have hq2 : |q| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub q F
    have h1 : (e + 1 / 2 ^ 47 - 1 / 2 ^ 50) * |F| ≤ 1 * |F| :=
      mul_le_mul_of_nonneg_right (by linarith only [he1]) hF0
    linarith only [this, hq', h1]
  obtain ⟨fq, hfq⟩ := divM_err m fN fD hD0 (by
    refine le_trans (hq2.trans (by linarith only [hv1] : 2 * |F| ≤ 2 ^ (1 : ℤ)))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨le_trans ?_ hlo, hv1.trans (one_le_zpow₀ (by norm_num) (by norm_num)), fq, ?_⟩
  · rw [show (1 : ℝ) / 2 ^ 64 = 2 ^ (-64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  rw [u2] at hfq
  have h4 : 2 * η ≤ 1 / 2 ^ 200 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-201 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 200 = 2 * 2 ^ (-201 : ℤ) by norm_num]
    linarith only [this]
  have h6 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 * |F| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
    norm_num
  have h3 := abs_sub_le (val (ExecFloat.Binary.div N D m)) q F
  have h7 := mul_le_mul_of_nonneg_left hq2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have h8 := mul_le_mul_of_nonneg_right hε hF0
  change |val (ExecFloat.Binary.div N D m) - q| ≤ _ at hfq
  linarith only [h3, h4, h6, h7, h8, hfq, hq', hF0]

/-- The test fails on the quotient of a zero. -/
private theorem zero_quot (m : Mode) {T : BitVec 32} (hT : ∀ z ∈ [0, 2 ^ 63],
    Mathri.F32.truncOK T (BitVec.ofNat 64 z) = false) {N D : Binary64} (fN : Fin64 N) (fD : Fin64 D)
    (h : val N = 0) (hD : val D ≠ 0) :
    Mathri.F32.truncOK T (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.div N D m))) = false := by
  obtain ⟨f, e⟩ := divM_spec m fN fD hD (by rw [h, zero_div, abs_zero]; positivity)
  rw [h, zero_div, roundAtM_of_onGrid m onGrid_zero] at e
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.div N D m) % 2 ^ 63 = 0 := by
    by_contra hc
    exact (val_word_sign _ f).2.2.1 hc e
  have hb := toNatBits_lt64 (ExecFloat.Binary.div N D m)
  exact hT _ (by
    rw [List.mem_cons, List.mem_singleton]
    omega)

/-! ## The kernels -/

def drop1 : Ren [.u32, .u32, .f32] [.u32, .f32]
  | _, .zero => .zero
  | _, .succ .zero => .zero
  | _, .succ (.succ v) => .succ v

/-- The quotient of `mathri_sincpif_p0_any`, `[ux, x]`. -/
def ker : Exp [.u32, .f32] .f64 := (quotWith Mathri.Sin.F32.CR.Gen.W id).rename drop1

/-- Its model. -/
noncomputable def kerF (m : Mode) (x : Binary32) : Binary64 := quotM m (ExecFloat.Binary.abs x)

private theorem ker_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF m x := by
  unfold ker kerF
  rw [Exp.rename_evalM m _ (quotWith Mathri.Sin.F32.CR.Gen.W id) drop1
    (.cons ux (.cons ux (.cons x .nil))) _ (by
    intro t v
    rcases v with _ | (_ | (_ | v))
    · rfl
    · rfl
    · rfl
    · exact nomatch v)]
  exact Mathri.Special.Sincpi.F32.P0.Any.quotWith_evalM m ux ux x

/-- The row kernel at `a - k/64` over `pi a`, `[ux, x]`. -/
def kerFma : Exp [.u32, .f32] .f64 :=
  .let_ "xd" (.ext (.abs (v# 1)))
  (.let_ "z" (.mul64 (v# 0) (.f64 0x4050000000000000))
  (.let_ "n" (.prim rintd (.tcons (v# 0) .tnil))
  (.note (.rem "r = a - n/64, exact; sin(pi*(n/64 + r)) by the row of n mod 128.") <|
   .let_ "r" (.mul64 (.sub64 (v# 1) (v# 0)) (.f64 0x3f90000000000000))
  (.let_ "i8" (.shl (.and (.prim rintw (.tcons (v# 2) .tnil)) (.word 127#32)) 3)
  (.let_ "s" ksinIR
    (.div64 (v# 0) (.mul64 (v# 5) (.f64 0x400921fb54442d18))))))))

/-- `r` and the row of the program with FMA. -/
def redF (m : Mode) (x : Binary32) : Binary64 × BitVec 32 :=
  let z := mul64M m (extM m (ExecFloat.Binary.abs x)) (f64w 0x4050000000000000)
  (mul64M m (ExecFloat.Binary.sub z (rintdS z) m) (f64w 0x3f90000000000000),
    (rintwS z &&& 127#32) <<< 3)

/-- The quotient of the program with FMA. -/
def kerFmaF (m : Mode) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.div (ksinM m (redF m x).2 (redF m x).1)
    (mul64M m (extM m (ExecFloat.Binary.abs x)) (f64w 0x400921fb54442d18)) m

private theorem kerFma_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kerFma.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      kerFmaF m x := by
  simp only [kerFma, Exp.evalM, Env.get, ksinIR_evalM]
  rfl

/-- The row kernel at `±0` on the rows of the integers. -/
private theorem ksin_zero (m : Mode) : ([0, 2 ^ 63].all fun z => [0#32, 512#32].all fun i =>
    ExecFloat.Binary.toNatBits (ksinM m i (ExecFloat.Binary.ofNatBits z)) % 2 ^ 63 == 0) = true := by
  cases m <;> float_decide [ksinM, cf]

private theorem ker_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2 ^ 14 ≤ F32.val (ExecFloat.Binary.abs x))
    (h23 : F32.val (ExecFloat.Binary.abs x) < 2 ^ 23) :
    Mathri.F32.truncOK 0x8000#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerF m x))) = false ∨
      ((2 : ℝ) ^ (-120 : ℤ) ≤ |sincpiR (F32.val (ExecFloat.Binary.abs x))| ∧
        |sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (kerF m x) ∧
        |val (kerF m x) - sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤
          3 / 2 / 2 ^ 39 * |sincpiR (F32.val (ExecFloat.Binary.abs x))|) := by
  have fa := F32.abs_fin hx
  set a := ExecFloat.Binary.abs x
  have h16 : 1 / 2 ^ 16 ≤ F32.val a := le_trans (by norm_num) hlo
  have h24 : F32.val a < 2 ^ 24 := h23.trans (by norm_num)
  have h0 : 0 ≤ F32.val a := le_trans (by positivity) hlo
  obtain ⟨fS, hS, hz⟩ := Mathri.Special.Sincpi.F32.P0.Any.sinV_spec m fa h0 h24
  obtain ⟨fD, hD⟩ := Mathri.Special.Sincpi.F32.P0.Any.den_spec m fa h16 h24
  by_cases hint : ∃ n : ℤ, F32.val a = n
  · obtain ⟨n, hn⟩ := hint
    left
    refine zero_quot m (by decide) fS fD (hz n hn) ?_
    intro hc
    rw [hc, zero_sub, abs_neg] at hD
    have hp : 0 < |Real.pi * F32.val a| :=
      abs_pos.2 (mul_pos Real.pi_pos (lt_of_lt_of_le (by positivity) hlo)).ne'
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 by norm_num) hp.le
    linarith only [hD, this, hp]
  · right
    have hd := Mathri.Special.Sincpi.F32.P0.Any.sin_dist fa h16 hint
    have hN : |val (sinV m a) - Real.sin (Real.pi * F32.val a)| ≤
        (1 / 2 ^ 39 + 1 / 2 ^ 100) * |Real.sin (Real.pi * F32.val a)| := by
      have h1 : (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 100 * |Real.sin (Real.pi * F32.val a)| := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
        norm_num
      rw [add_mul]; exact hS.trans (add_le_add le_rfl h1)
    exact quot_spec m fS fD hlo h23 (by positivity) (by norm_num) hN hD hd (by norm_num)

private theorem kerFma_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2 ^ 14 ≤ F32.val (ExecFloat.Binary.abs x))
    (h23 : F32.val (ExecFloat.Binary.abs x) < 2 ^ 23) :
    Mathri.F32.truncOK 0x200#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (kerFmaF m x))) = false ∨
      ((2 : ℝ) ^ (-120 : ℤ) ≤ |sincpiR (F32.val (ExecFloat.Binary.abs x))| ∧
        |sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (kerFmaF m x) ∧
        |val (kerFmaF m x) - sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤
          1 / 2 ^ 46 * |sincpiR (F32.val (ExecFloat.Binary.abs x))|) := by
  have fa := F32.abs_fin hx
  unfold kerFmaF redF
  set a := ExecFloat.Binary.abs x
  have h16 : 1 / 2 ^ 16 ≤ F32.val a := le_trans (by norm_num) hlo
  have h24 : F32.val a < 2 ^ 24 := h23.trans (by norm_num)
  have h0 : 0 ≤ F32.val a := le_trans (by positivity) hlo
  obtain ⟨fX, eX⟩ := extM_spec m fa
  obtain ⟨fD, hD⟩ := Mathri.Special.Sincpi.F32.P0.Any.den_spec m fa h16 h24
  have ew : (ExecFloat.Binary.ofNatBits 0x400921fb54442d18 : Binary64) = f64w 0x400921fb54442d18 := rfl
  rw [ew] at fD hD
  obtain ⟨f64f, v64⟩ := of_decodes (w := 0x4050000000000000) (q := 64) (by decide +kernel)
  obtain ⟨fi, vi⟩ := of_decodes (w := 0x3f90000000000000) (q := 1 / 64) (by decide +kernel)
  push_cast at v64 vi
  change val (f64w 0x4050000000000000) = 64 at v64
  change val (f64w 0x3f90000000000000) = 1 / 64 at vi
  change Fin64 (f64w 0x4050000000000000) at f64f
  change Fin64 (f64w 0x3f90000000000000) at fi
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 100 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 100 ≤ 2 ^ (100 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  set v := F32.val a with hv
  have hg := F32.onGrid_val fa
  have hvb : |v * 64| ≤ 2 ^ 29 := by
    rw [abs_of_nonneg (by positivity)]; linarith only [h23]
  have gz : OnGrid (v * 64) := by
    obtain ⟨n, e, hne, hn, he⟩ := F64.onGrid_val fX
    rw [eX] at hne
    refine ⟨n, e + 6, ?_, hn, by omega⟩
    rw [hne, zpow_add₀ (by norm_num)]; norm_num; ring
  obtain ⟨fz, ez⟩ := mulM_exact m fX f64f (by
    rw [eX, v64]; exact big _ (hvb.trans (by norm_num))) (by rw [eX, v64]; exact gz)
  rw [eX, v64] at ez
  set z := mul64M m (extM m a) (f64w 0x4050000000000000)
  obtain ⟨K, hK, fn, vn, hk⟩ := rint_spec fz (by
    rw [ez]; exact lt_of_le_of_lt hvb (by norm_num))
  have hk' : ((rintwS z).toNat : ℤ) % 128 = K % 128 := hk
  rw [ez] at hK
  have hK' := abs_le.1 hK
  have gd : OnGrid (v * 64 - K) := by
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-14) (by
      rw [← hv, abs_of_nonneg h0]; exact le_trans (by norm_num) hlo)
    have e : v * 64 - K = ((n - K * 2 ^ 31 : ℤ) : ℝ) * (2 : ℝ) ^ (-31 : ℤ) := by
      rw [hv, hn]; push_cast; norm_num; ring
    have hb : |(n - K * 2 ^ 31 : ℤ)| ≤ 2 ^ 53 := by
      have h1 : |((n - K * 2 ^ 31 : ℤ) : ℝ) * (2 : ℝ) ^ (-31 : ℤ)| ≤ 1 / 2 := e ▸ hK
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h1
      have h2 : |((n - K * 2 ^ 31 : ℤ) : ℝ)| ≤ 2 ^ 30 := by
        rw [show (2 : ℝ) ^ (-31 : ℤ) = 1 / 2 ^ 31 by norm_num] at h1
        exact le_of_mul_le_mul_right (h1.trans_eq (by norm_num : (1 : ℝ) / 2 = 2 ^ 30 * (1 / 2 ^ 31)))
          (by positivity)
      have h3 : |(n - K * 2 ^ 31 : ℤ)| ≤ 2 ^ 30 := by exact_mod_cast h2
      exact h3.trans (by norm_num)
    rw [e]
    exact onGrid_of_int_le _ _ hb (by norm_num)
  obtain ⟨fd, ed⟩ := subM_exact m fz fn (by
    rw [ez, vn]; exact big _ (hK.trans (by norm_num))) (by rw [ez, vn]; exact gd)
  rw [ez, vn] at ed
  set d := ExecFloat.Binary.sub z (rintdS z) m
  have gr : OnGrid (v - K / 64) := by
    have e : v - K / 64 = (v * 64 - K) * (2 : ℝ) ^ (-6 : ℤ) := by norm_num; ring
    obtain ⟨n, ex, hne, hn, hex⟩ := gd
    by_cases hz0 : v * 64 - K = 0
    · rw [e, hz0, zero_mul]; exact onGrid_zero
    obtain ⟨n', hn'⟩ := F32.exists_int_of_le hg (-14) (by
      rw [← hv, abs_of_nonneg h0]; exact le_trans (by norm_num) hlo)
    have e' : v - K / 64 = ((n' - K * 2 ^ 31 : ℤ) : ℝ) * (2 : ℝ) ^ (-37 : ℤ) := by
      rw [hv, hn']; push_cast; norm_num; ring
    have hb : |(n' - K * 2 ^ 31 : ℤ)| ≤ 2 ^ 53 := by
      have h1 : |((n' - K * 2 ^ 31 : ℤ) : ℝ) * (2 : ℝ) ^ (-37 : ℤ)| ≤ 1 / 128 := by
        rw [← e', show v - K / 64 = (v * 64 - K) / 64 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 64)]
        linarith only [hK]
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
        show (2 : ℝ) ^ (-37 : ℤ) = 1 / 2 ^ 37 by norm_num] at h1
      have h2 : |((n' - K * 2 ^ 31 : ℤ) : ℝ)| ≤ 2 ^ 30 :=
        le_of_mul_le_mul_right (h1.trans_eq (by norm_num : (1 : ℝ) / 128 = 2 ^ 30 * (1 / 2 ^ 37)))
          (by positivity)
      have h3 : |(n' - K * 2 ^ 31 : ℤ)| ≤ 2 ^ 30 := by exact_mod_cast h2
      exact h3.trans (by norm_num)
    rw [e']
    exact onGrid_of_int_le _ _ hb (by norm_num)
  have erv : (v * 64 - K) * (1 / 64) = v - K / 64 := by ring
  have hrb : |v - K / 64| ≤ 1 / 128 := by
    rw [show v - K / 64 = (v * 64 - K) / 64 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith only [hK]
  obtain ⟨fr, er⟩ := mulM_exact m fd fi (by
    rw [ed, vi, erv]; exact big _ (hrb.trans (by norm_num))) (by rw [ed, vi, erv]; exact gr)
  rw [ed, vi, erv] at er
  set r := mul64M m d (f64w 0x3f90000000000000)
  set i8 := (rintwS z &&& 127#32) <<< 3 with hi8
  have hj : (K % 128).toNat < 128 := by omega
  have hi : i8.toNat = 8 * (K % 128).toNat := by
    rw [hi8, BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  by_cases hint : ∃ n : ℤ, v = n
  · obtain ⟨n, hn⟩ := hint
    left
    have hKn : K = 64 * n := by
      have h1 : |((64 * n - K : ℤ) : ℝ)| ≤ 1 / 2 := by
        push_cast; rw [show (64 : ℝ) * n - K = v * 64 - K by rw [hn]; ring]; exact hK
      have h2 : |(64 * n - K : ℤ)| < 1 := by
        have : |((64 * n - K : ℤ) : ℝ)| < 1 := h1.trans_lt (by norm_num)
        exact_mod_cast this
      have := Int.abs_lt_one_iff.1 h2
      omega
    have r0 : val r = 0 := by rw [er, hn, hKn]; push_cast; ring
    have hi0 : i8 = 0#32 ∨ i8 = 512#32 := by
      have : (K % 128).toNat = 0 ∨ (K % 128).toNat = 64 := by omega
      rcases this with h | h
      · exact .inl (BitVec.eq_of_toNat_eq (by rw [hi, h]; rfl))
      · exact .inr (BitVec.eq_of_toNat_eq (by rw [hi, h]; rfl))
    have key : ∀ z ∈ [0, 2 ^ 63], ∀ i ∈ [0#32, 512#32],
        Fin64 (ksinM m i (ExecFloat.Binary.ofNatBits z)) ∧
          val (ksinM m i (ExecFloat.Binary.ofNatBits z)) = 0 := by
      intro z hz i hi
      exact zero_of_magword (beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 (ksin_zero m) z hz) i hi))
    have hk0 : Fin64 (ksinM m i8 r) ∧ val (ksinM m i8 r) = 0 := by
      have hi' : i8 ∈ [0#32, 512#32] := by rcases hi0 with h | h <;> simp [h]
      have h2 : r = ExecFloat.Binary.ofNatBits 0 ∨ r = ExecFloat.Binary.ofNatBits (2 ^ 63) :=
        Mathri.Pi.eq_zero_word fr r0
      rcases h2 with e | e <;> rw [e]
      · exact key 0 (by simp) _ hi'
      · exact key (2 ^ 63) (by simp) _ hi'
    refine zero_quot m (by decide) hk0.1 fD hk0.2 ?_
    intro hc
    rw [hc, zero_sub, abs_neg] at hD
    have hp : 0 < |Real.pi * v| := abs_pos.2 (mul_pos Real.pi_pos (lt_of_lt_of_le (by positivity) hlo)).ne'
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 by norm_num) hp.le
    linarith only [hD, this, hp]
  · right
    have hd := Mathri.Special.Sincpi.F32.P0.Any.sin_dist fa h16 hint
    obtain ⟨fk, ek⟩ := ksinM_err m hi hj fr (by rw [er]; exact hrb.trans (by norm_num))
    have es : Real.sin (Real.pi * (((K % 128).toNat : ℝ) / 64 + val r)) = Real.sin (Real.pi * v) := by
      have hq : (K : ℝ) = ((K % 128).toNat : ℝ) + 128 * ((K / 128 : ℤ) : ℝ) := by
        have h : K = ((K % 128).toNat : ℤ) + 128 * (K / 128) := by omega
        exact_mod_cast h
      rw [er, show Real.pi * (((K % 128).toNat : ℝ) / 64 + (v - K / 64)) =
        Real.pi * v - ((K / 128 : ℤ) : ℝ) * (2 * Real.pi) by rw [hq]; ring]
      exact Real.sin_sub_int_mul_two_pi _ _
    rw [es] at ek
    have hN : |val (ksinM m i8 r) - Real.sin (Real.pi * v)| ≤
        (10 / 2 ^ 53 + 1 / 2 ^ 100) * |Real.sin (Real.pi * v)| := by
      have h1 : 200 * η ≤ 1 / 2 ^ 100 * |Real.sin (Real.pi * v)| := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
        have h2 : η ≤ 1 / 2 ^ 200 :=
          (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -200)).trans (by norm_num)
        exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by norm_num)
      rw [add_mul]; exact ek.trans (add_le_add le_rfl h1)
    exact quot_spec m fk fD hlo h23 (by positivity) (by norm_num) hN hD hd (by norm_num)

/-! ## The programs -/

/-- `mathri_sincpif_in` without FMA, outside round-to-nearest. -/
def fn : Fn1I := cutFn R 0x8000#32 ker els "mathri_sincpif_in"

/-- The same with FMA. -/
def fnFma : Fn1I := cutFn R 0x200#32 kerFma els "mathri_sincpif_in"

/-- Right ends or NaN, in every mode. -/
private theorem cut_spec (m : Mode) (T : BitVec 32) (T0 : 0 < T.toNat) (hT : T.toNat < 2 ^ 27)
    {k : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hk : ∀ ux x, k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {ε : ℝ} (ε0 : 0 ≤ ε) (hε : ε * 2 ^ 53 * (1 + 1 / 2 ^ 10) ≤ T.toNat) (hε1 : ε ≤ 1 / 2 ^ 11)
    (hK : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 14 ≤ F32.val (ExecFloat.Binary.abs x) →
      F32.val (ExecFloat.Binary.abs x) < 2 ^ 23 →
      Mathri.F32.truncOK T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (K x))) = false ∨
        ((2 : ℝ) ^ (-120 : ℤ) ≤ |sincpiR (F32.val (ExecFloat.Binary.abs x))| ∧
          |sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤ 2 ^ (127 : ℤ) ∧ Fin64 (K x) ∧
          |val (K x) - sincpiR (F32.val (ExecFloat.Binary.abs x))| ≤
            ε * |sincpiR (F32.val (ExecFloat.Binary.abs x))|))
    (name : String) (x : Binary32) :
    NaNOr (fun _ => True) sincpiR x ((cutFn R T k els name).runM m x) := by
  rw [Mathri.F32.cutFn_runM m R T hk name x (els_evalM m x)]
  refine Mathri.F32.cutF_specExc R_ok T0 hT ε0 hε hε1 els_spec (fun x hx _ _ h1 h2 => ?_) x
  have e1 : Mathri.F32.wordAbs32 R.lo = 1 / 2 ^ 14 := by unfold Mathri.F32.wordAbs32 R; norm_num
  have e2 : Mathri.F32.wordAbs32 R.hi = 2 ^ 23 := by unfold Mathri.F32.wordAbs32 R; norm_num
  rw [e1] at h1; rw [e2] at h2
  have va := F32.val_abs hx
  have es : sincpiR (F32.val (ExecFloat.Binary.abs x)) = sincpiR (F32.val x) := by
    rw [va, CR.sincpiR_abs]
  refine (hK x hx (va ▸ h1) (va ▸ h2)).imp_right ?_
  rw [es]
  exact fun h => ⟨trivial, h⟩

theorem fn_spec (m : Mode) (x : Binary32) : NaNOr (fun _ => True) sincpiR x (fn.runM m x) :=
  cut_spec m _ (by decide) (by decide) (ker_evalM m) (ε := 3 / 2 / 2 ^ 39) (by positivity)
    (by rw [show (0x8000#32).toNat = 0x8000 from rfl]; norm_num) (by norm_num)
    (fun _ hx h1 h2 => ker_spec m hx h1 h2) _ x

theorem fnFma_spec (m : Mode) (x : Binary32) :
    NaNOr (fun _ => True) sincpiR x (fnFma.runM m x) :=
  cut_spec m _ (by decide) (by decide) (kerFma_evalM m) (ε := 1 / 2 ^ 46) (by positivity)
    (by rw [show (0x200#32).toNat = 0x200 from rfl]; norm_num) (by norm_num)
    (fun _ hx h1 h2 => kerFma_spec m hx h1 h2) _ x

/-! ## The registrations -/

/-- A program that is right or NaN, before one that keeps the promise. -/
theorem orElse_spec {g : Binary32 → Binary32 × Binary32}
    (hg : ∀ x, NaNOr (fun _ => True) sincpiR x (g x)) {f : Binary32 → Binary32 × Binary32}
    (hf : SincpiSpec32In f) :
    SincpiSpec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x, ¬ F32.Fin32 x → (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := by
    intro x c
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact (c s.1).elim
  have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
    Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
  have inff : ∀ z : Binary32, ExecFloat.Binary.isFinite z = false → ¬F32.Fin32 z :=
    fun z hz f => Bool.false_ne_true (hz.symm.trans f)
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨fun x hx => ?_, ?_, ?_, fun x c => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key _ (inff _ (by decide +kernel))]; exact h2
  · dsimp only
    rw [key _ (inff _ (by decide +kernel))]; exact h3
  · dsimp only
    rw [key x (nf x c)]; exact h4 x c

/-- A program that is right or NaN, as a `Mathri.TryIn`. -/
def entry (g : Fn1I) (hg : ∀ m x, NaNOr (fun _ => True) sincpiR x (g.runM m x))
    (thm : String) : TryIn where
  F := sincpifIn
  onRun := SincpiSpec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1I.runM_nearest f
    change SincpiSpec32In f.run ↔ SincpiSpec32In (f.runM .nearest)
    rw [e]
  fn := g
  anyMode m _ hf := orElse_spec (hg m) hf
  theorem_ := thm

/-- `mathri_sincpif_in` without FMA. -/
def tryIn : TryIn := entry fn fn_spec "Mathri.Special.Sincpi.F32.IN.AnyMode.tryIn"

/-- `mathri_sincpif_in` with FMA. -/
def tryInFma : TryIn := entry fnFma fnFma_spec "Mathri.Special.Sincpi.F32.IN.AnyMode.tryInFma"

end Mathri.Special.Sincpi.F32.IN.AnyMode
