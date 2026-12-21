/-
The binary64 `erf` programs (`Mathri.Erf.e64IR`) on the words of `Mathri.Erf.F64.Data`, and their
promise:

* round-to-nearest, `s + l` last: within an ulp of `erf x` (`e64_rn_spec`), and the ends;
* the directed modes, `Mathri.F64.fixDD` last: within an ulp on every finite input
  (`e64_dir_spec`);
* together, as `Mathri.AltMode64` (`erf_alt64_spec`).

On `|x| < 2^-30` the integer path (`Mathri.Erf.e64Tiny_spec`), on `[2^-30, 95/16)` the kernel
(`Mathri.Erf.e64Ker_spec`), above `±1` (`Mathri.Erf.erf_big64`).
-/
module

public import Mathri.Erf.F64.Kernel
public import Mathri.Erf.F64.Tiny
public import Mathri.Erf.Promise
public import Mathri.Promise.Alt64
public import Mathri.IR.Mode64
import Mathri.Erf.F64.Range
import Mathri.F64.ModeDD
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf.F64.Data (words)

set_option exponentiation.threshold 2000

noncomputable def e64Fin (dir : Bool) : Mode → Binary64 → Binary64 → Binary64 :=
  if dir then fixDD else finRN

theorem e64KerIR_evalM (m : Mode) (pool : Nat → Binary32) (W : E64Words) (x : Binary64) :
    (e64KerIR (Γ := []) W).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((e64KerM m W x).1, (e64KerM m W x).2, ()) :=
  e64KerIRG_evalM (sm := e64SmallM m W) (ce := e64CellM m W) m pool x
    (e64SmallIR_evalM m pool W (bits64 x &&& 0x7fffffffffffffff#64) (bits64 x) x .nil)
    (e64CellIR_evalM (Γ := [.u64, .f64]) m pool W (bits64 x &&& 0x7fffffffffffffff#64)
      (.cons (bits64 x) (.cons x .nil)))

theorem e64FinIR_evalM (dir : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (s l : Binary64) (ρ : Env Γ) :
    (e64FinIR dir).evalM m pool (.cons l (.cons s ρ)) = e64Fin dir m s l := by
  cases dir <;> rfl

/-- The program of `dir` from the kernel `K`, named `name`, runs `e64FG` on the kernels `kp`. -/
theorem e64IRG_runM {K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {kp : Mode → Binary64 → Binary64 × Binary64}
    (hK : ∀ (m : Mode) (pool : Nat → Binary32) (x : Binary64), K.evalM m pool
      (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      ((kp m x).1, (kp m x).2, ()))
    (dir : Bool) (name : String) (m : Mode) (x : Binary64) :
    (⟨name, e64IRG K dir⟩ : Fn1D).runM m x = e64FG (kp m) (e64Fin dir) m x := by
  unfold Fn1D.runM e64IRG e64FG
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, hK, e64FinIR_evalM,
    tinyIR_evalM, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, show (BitVec.ofNat 64 wBig64).toNat = wBig64 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl, eNaN64]
  rfl

/-- The program of `dir`, named `name`. -/
def e64Fn (dir : Bool) (W : E64Words) (name : String) : Fn1D := ⟨name, e64IR dir W⟩

theorem e64Fn_runM (dir : Bool) (W : E64Words) (name : String) (m : Mode) (x : Binary64) :
    (e64Fn dir W name).runM m x = e64F (e64Fin dir) m W x :=
  e64IRG_runM (fun m pool x => e64KerIR_evalM m pool W x) dir name m x

/-! ## The ends and the range -/

private theorem fin_one : Fin64 (f64w eOne64) ∧ val (f64w eOne64) = 1 := by
  have h := val_ofNatBits_normal false 1023 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [Bool.false_eq_true, ite_false] at h
  refine ⟨h.1, ?_⟩
  have e : (eOne64 : ℕ) = 0 + 1023 * 2 ^ 52 + 0 := by unfold eOne64; norm_num
  rw [e, h.2]; norm_num

private theorem fin_mone : Fin64 (f64w eMOne64) ∧ val (f64w eMOne64) = -1 := by
  have h := val_ofNatBits_normal true 1023 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [ite_true] at h
  refine ⟨h.1, ?_⟩
  have e : (eMOne64 : ℕ) = 2 ^ 63 + 1023 * 2 ^ 52 + 0 := by unfold eMOne64; norm_num
  rw [e, h.2]; norm_num

private theorem wa_big : wordAbs wBig64 = 95 / 16 := by unfold wordAbs wBig64; norm_num

/-- `±1` beyond `95/16`. -/
theorem e64_big {x : Binary64} (hx : Fin64 x) (hb : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    let y := if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then f64w eOne64 else f64w eMOne64
    Fin64 y ∧ |val y - erf (val x)| ≤ ulp (erf (val x)) := by
  intro y
  have hw := toNatBits_lt64 x
  have hax : (95 : ℝ) / 16 ≤ |val x| := wa_big ▸ word_ge hx (by unfold wBig64; norm_num) hb
  obtain ⟨-, hpos, hneg⟩ := le_abs_of_word hx (T := 1025) (by norm_num) (by unfold wBig64 at hb; omega)
  have hu : (1 : ℝ) / 2 ^ 54 ≤ ulp (erf (val x)) := by
    have h1 := ulp_ge (erf (val x))
    obtain ⟨hb1, hb2⟩ := erf_big64 hax
    have : |erf (val x)| = |erf (|val x|)| := by
      rcases le_or_gt 0 (val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, erf_neg, abs_neg]
    rw [this, abs_of_pos (by linarith)] at h1
    have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [this] at h1
    nlinarith
  by_cases hs : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · have hy : y = f64w eOne64 := ite_eq_left hs
    rw [hy]
    obtain ⟨f1, v1⟩ := fin_one
    refine ⟨f1, ?_⟩
    have h0 := hpos (by omega)
    rw [abs_of_nonneg h0] at hax
    obtain ⟨hb1, hb2⟩ := erf_big64 hax
    rw [v1, abs_of_pos (by linarith)]; linarith
  · have hy : y = f64w eMOne64 := ite_eq_right hs
    rw [hy]
    obtain ⟨f1, v1⟩ := fin_mone
    refine ⟨f1, ?_⟩
    have h0 := hneg (by omega)
    rw [abs_of_nonpos h0] at hax
    obtain ⟨hb1, hb2⟩ := erf_big64 hax
    rw [erf_neg] at hb1 hb2
    rw [v1, abs_of_neg (by linarith)]; linarith

/-- The integer path keeps `±0`. -/
theorem e64Tiny_zero {x : Binary64} (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) : e64Tiny x = x := by
  have hw := toNatBits_lt64 x
  unfold e64Tiny
  have hT : tyN (ExecFloat.Binary.toNatBits x) = 0 ∧ tyX (ExecFloat.Binary.toNatBits x) = 0 := by
    have hE : tyE (ExecFloat.Binary.toNatBits x) = 0 := by unfold tyE; omega
    have hM : tyM (ExecFloat.Binary.toNatBits x) = 0 := by unfold tyM; rw [ite_eq_left hE]; omega
    have hT0 : tT (tyM (ExecFloat.Binary.toNatBits x)) = 0 := by rw [hM]; rfl
    have hJ : tyJ (ExecFloat.Binary.toNatBits x) = 0 := by unfold tyJ; rw [hT0]; norm_num
    refine ⟨?_, ?_⟩
    · unfold tyN; rw [hT0, hJ]; norm_num
    · unfold tyX; rw [ite_eq_left hE, hJ]
  rw [tinyWord_toNat, sp64_bits, hT.1, hT.2]
  have : ExecFloat.Binary.toNatBits x / 2 ^ 63 * 2 ^ 63 + 0 * 2 ^ 52 + 0 = ExecFloat.Binary.toNatBits x := by
    omega
  rw [this, Nat.mod_eq_of_lt hw]
  exact ExecFloat.Binary.ofNatBits_toNatBits x

/-! ## Finite inputs -/

private theorem erf_tiny_lb : (2 : ℝ) ^ (-1000 : ℤ) ≤ erf (2 ^ (-30 : ℤ)) := by
  have h := erf_lin (a := (2 : ℝ) ^ (-30 : ℤ)) (by positivity) le_rfl
  have hs : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d2; nlinarith
  have hk : 1 ≤ 2 / √Real.pi := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]; linarith
  have ha : (0 : ℝ) < 2 ^ (-30 : ℤ) := by positivity
  have h1 := (abs_le.1 h).1
  have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-30 : ℤ) / 2 := by
    rw [show (2 : ℝ) ^ (-30 : ℤ) / 2 = 2 ^ (-31 : ℤ) by
      rw [show (-31 : ℤ) = -30 - 1 by norm_num, zpow_sub₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-30 : ℤ) ≤ 2 / √Real.pi * 2 ^ (-30 : ℤ) := le_mul_of_one_le_left ha.le hk
  have h4 : (2 : ℝ) ^ (-30 : ℤ) * (1 / 2 ^ 61) ≤ 2 ^ (-30 : ℤ) / 2 := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_left ha.le (by norm_num) (by norm_num)
  set a : ℝ := 2 ^ (-30 : ℤ)
  set K : ℝ := 2 / √Real.pi * a
  set t : ℝ := a * (1 / 2 ^ 61)
  set b : ℝ := 2 ^ (-1000 : ℤ)
  clear_value a K t b
  linarith only [h1, h2, h3, h4]

/-- `|erf x| ≥ 2^-1000` from `|x| ≥ 2^-30`. -/
theorem erf_abs_lb {v : ℝ} (hv : (2 : ℝ) ^ (-30 : ℤ) ≤ |v|) : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erf v| := by
  have hm : erf (2 ^ (-30 : ℤ)) ≤ erf |v| := strictMono_erf.monotone hv
  have he : |erf v| = erf |v| := by
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← abs_of_nonneg h]; exact erf_nonneg (abs_nonneg v))]
    · have := erf_nonneg (x := -v) (by linarith)
      rw [erf_neg] at this
      rw [abs_of_neg h, erf_neg, abs_of_nonpos (by linarith)]
  rw [he]; exact erf_tiny_lb.trans hm

/-- A kernel, on the finite `2^-30 ≤ |x| < 95/16`, returns a pair `(s, l)` that bounds `erf x`
(`Mathri.Erf.PairOK`). -/
def KerPair (kp : Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64 →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64 → PairOK (val x) (kp x)

/-- **Every finite input**, given that the last step `fin` keeps an ulp from the kernel's pair. -/
theorem e64FG_fin {kp : Binary64 → Binary64 × Binary64} (hK : KerPair kp)
    (fin : Mode → Binary64 → Binary64 → Binary64) (m : Mode)
    (hfin : ∀ (v : ℝ) (p : Binary64 × Binary64), (2 : ℝ) ^ (-1000 : ℤ) ≤ |erf v| → PairOK v p →
      Fin64 (fin m p.1 p.2) ∧ |val (fin m p.1 p.2) - erf v| ≤ ulp (erf v))
    {x : Binary64} (hx : Fin64 x) :
    Fin64 (e64FG kp fin m x) ∧ |val (e64FG kp fin m x) - erf (val x)| ≤ ulp (erf (val x)) := by
  have hlt := sp64_fin_lt hx
  unfold e64FG
  dsimp only
  rw [word64_abs_toNat, sp64_bits,
    ite_eq_left (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000)]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64
  · rw [ite_eq_left hb]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64
    · rw [ite_eq_left ht]; exact e64Tiny_spec hx ht
    · rw [ite_eq_right ht]
      have hx30 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| :=
        (show wordAbs wTiny64 = 2 ^ (-30 : ℤ) by unfold wordAbs wTiny64; norm_num) ▸
          word_ge hx (by unfold wTiny64; norm_num) ht
      exact hfin _ _ (erf_abs_lb hx30) (hK hx ht hb)
  · rw [ite_eq_right hb]; exact e64_big hx hb

/-- Round-to-nearest: `RN(s + l)`. -/
theorem finRN_ok (v : ℝ) (p : Binary64 × Binary64) (_h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erf v|) (h : PairOK v p) :
    Fin64 (finRN .nearest p.1 p.2) ∧ |val (finRN .nearest p.1 p.2) - erf v| ≤ ulp (erf v) := by
  obtain ⟨f1, f2, e3, e4, -, e6⟩ := h
  have hr : |val p.1 + val p.2| ≤ 2 ^ (1023 : ℤ) := by
    have : |val p.1 + val p.2| ≤ |val p.1| + |val p.2| := abs_add_le _ _
    have h1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1022 : ℤ) / 2 := by
      rw [show (2 : ℝ) ^ (1022 : ℤ) / 2 = 2 ^ (1021 : ℤ) by
        rw [show (1022 : ℤ) = 1021 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h1022 : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hp : (0 : ℝ) ≤ 2 ^ (1022 : ℤ) := by positivity
    linarith only [this, e4, e6, h1000, h1022, hp]
  obtain ⟨f, vf⟩ := addM_spec (m := .nearest) f1 f2 hr
  refine ⟨f, ?_⟩
  unfold finRN add64M
  rw [vf]
  apply F64.faithful
  have hu := ulp_ge (erf v)
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at e3
  have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [h53] at hu
  have ha : 0 ≤ |erf v| := abs_nonneg _
  nlinarith only [e3, hu, ha]

/-- The directed modes: `fixDD`. -/
theorem fixDD_ok {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (v : ℝ)
    (p : Binary64 × Binary64) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erf v|) (h : PairOK v p) :
    Fin64 (fixDD m p.1 p.2) ∧ |val (fixDD m p.1 p.2) - erf v| ≤ ulp (erf v) := by
  obtain ⟨f1, f2, e3, e4, e5, e6⟩ := h
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at e3
  exact fixDD_faithful hm f1 f2 e5 e6 e4 h0 e3

/-! ## The ends -/

/-- The ends, whatever the kernel. -/
theorem e64FG_ends (kp : Binary64 → Binary64 × Binary64)
    (fin : Mode → Binary64 → Binary64 → Binary64) (m : Mode) : ErfEnds64 (e64FG kp fin m) :=
    by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold e64FG
    dsimp only
    rw [word64_abs_toNat, ite_eq_right
        (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    decide
  · unfold e64FG
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold e64FG
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have hz := sp64_zero hx h0
    unfold e64FG
    dsimp only
    rw [word64_abs_toNat, hz]
    exact e64Tiny_zero hz

/-! ## The programs -/

/-- **Round-to-nearest**: within an ulp of `erf x`, for a program `fn` running `e64FG` on the
kernels `K`. -/
theorem e64_rn_of {K : Mode → Binary64 → Binary64 × Binary64} (hK : ∀ m, KerPair (K m))
    (fn : Fn1D) (hrun : ∀ x, fn.runM .nearest x = e64FG (K .nearest) finRN .nearest x) :
    ErfSpec64 fn.run 0 := by
  have h : fn.run = e64FG (K .nearest) finRN .nearest := by
    funext x; rw [← Fn1D.runM_nearest, hrun]
  rw [h]
  refine ⟨fun x hx => ?_, e64FG_ends _ _ _⟩
  rw [zpow_zero, one_mul]
  exact e64FG_fin (hK _) finRN .nearest finRN_ok hx

/-- **The directed modes**: within an ulp of `erf x` on every finite input, for a program `fn`
running `e64FG` with `fixDD` last. -/
theorem e64_dir_of {K : Mode → Binary64 → Binary64 × Binary64} (hK : ∀ m, KerPair (K m))
    (fn : Fn1D) (hrun : ∀ m x, fn.runM m x = e64FG (K m) fixDD m x) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (fn.runM m x) ∧ |val (fn.runM m x) - erf (val x)| ≤ ulp (erf (val x)) := by
  rw [hrun]
  exact e64FG_fin (hK m) fixDD m (fun v p h0 h => fixDD_ok hm v p h0 h) hx

private theorem alt_cond {x : Binary64} : alt64Cond 0x7ff0000000000000#64 x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show (0x7ff0000000000000#64 : BitVec 64).toNat = 0x7ff0000000000000 from rfl]
  have := toNatBits_lt64 x
  constructor
  · intro h; exact (fin_iff_word64 x).2 (by omega)
  · intro h; have := (fin_iff_word64 x).1 h; omega

/-- **Within an ulp in every mode of C**, as `Mathri.AltMode64`: the program `f` of
round-to-nearest in it, and on every finite input the program `g` in the directed modes, which
keeps the ends. -/
theorem erf_alt64_of {f g : Fn1D} (hf : ErfSpec64 f.run 0)
    (hdir : ∀ m : Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    Fin64 x →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - erf (val x)| ≤ ulp (erf (val x)))
    (hends : ∀ m, ErfEnds64 (g.runM m)) (m : Mode) (hm : m.InC) :
    ErfSpec64 (f.runAlt64 g 0x7ff0000000000000#64 m) 0 := by
  obtain ⟨hf, hfends⟩ := hf
  by_cases hn : m = .nearest
  · have : f.runAlt64 g 0x7ff0000000000000#64 m = f.run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => absurd hn h.1)]
    rw [this]; exact ⟨hf, hfends⟩
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
    rcases hm with h | h
    · exact absurd h hn
    · exact h
  have hfin : ∀ x, Fin64 x → f.runAlt64 g 0x7ff0000000000000#64 m x = g.runM m x :=
      fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_left ⟨hn, alt_cond.2 hx⟩]
  have hnf : ∀ x, ¬ Fin64 x → f.runAlt64 g 0x7ff0000000000000#64 m x = f.run x :=
      fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_right fun h => hx (alt_cond.1 h.2)]
  obtain ⟨-, -, -, hz⟩ := hends m
  obtain ⟨hnan, hinf, hninf, -⟩ := hfends
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hfin x hx, zpow_zero, one_mul]; exact hdir m hd x hx
  · rw [hnf x (sp64_nan_not_fin hx)]; exact hnan x hx
  · rw [hnf _ (by decide)]; exact hinf
  · rw [hnf _ (by decide)]; exact hninf
  · rw [hfin x hx]; exact hz x hx h0

theorem e64Ker_pair (m : Mode) : KerPair (e64KerM m words) := fun hx h1 h2 => e64Ker_spec m hx h1 h2

/-- **Round-to-nearest**: within an ulp of `erf x`. -/
theorem e64_rn_spec (name : String) : ErfSpec64 (e64Fn false words name).run 0 :=
  e64_rn_of (K := fun m => e64KerM m words) e64Ker_pair _ fun x => by rw [e64Fn_runM]; rfl

/-- **The directed modes**: within an ulp of `erf x` on every finite input. -/
theorem e64_dir_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) :
    Fin64 ((e64Fn true words name).runM m x) ∧
      |val ((e64Fn true words name).runM m x) - erf (val x)| ≤ ulp (erf (val x)) :=
  e64_dir_of (K := fun m => e64KerM m words) e64Ker_pair _ (fun m x => by rw [e64Fn_runM]; rfl) hm
    hx

/-- The programs of the directed modes keep the ends as well. -/
theorem e64_dir_ends_of {K : Mode → Binary64 → Binary64 × Binary64} (fn : Fn1D)
    (hrun : ∀ m x, fn.runM m x = e64FG (K m) fixDD m x) (m : Mode) : ErfEnds64 (fn.runM m) := by
  rw [show fn.runM m = e64FG (K m) fixDD m from funext (hrun m)]
  exact e64FG_ends _ _ _

/-- The programs of the directed modes keep the ends as well. -/
theorem e64_dir_ends (name : String) (m : Mode) : ErfEnds64 ((e64Fn true words name).runM m) :=
  e64_dir_ends_of (K := fun m => e64KerM m words) _ (fun m x => by rw [e64Fn_runM]; rfl) m

/-- **Within an ulp in every mode of C**, as `Mathri.AltMode64`: the program of round-to-nearest
in it, and on every finite input the program of `fixDD` in the directed modes. -/
theorem erf_alt64_spec (f g : String) (m : Mode) (hm : m.InC) :
    ErfSpec64 ((e64Fn false words f).runAlt64 (e64Fn true words g) 0x7ff0000000000000#64 m) 0 :=
  erf_alt64_of (e64_rn_spec f) (fun _ hm' _ hx => e64_dir_spec g hm' hx) (e64_dir_ends g) m hm

end Mathri.Erf
