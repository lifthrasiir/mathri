/-
The kernel of the table-free binary64 `sinpi` and `cospi` within `2^3` ulps: on `|t| ≤ 1/2`, with
`s = t·t`,

    sin(πt) ≈ t·(c0 + c1·s + … + c7·s^7)             (Estrin)

within `7.88·2^-53` relative, with FMA or without (`nf`), piece by piece in `S = t²`: as the kernel
within `2^2` ulps (`Mathri.Pi.F64.P2.Kernel`), without its split of `c0` and one term shorter.
-/
module

public import Mathri.Pi.F64.Mod1.Ker
import Mathri.F64.Err
import Mathri.F64.EFT
public import Mathri.Real.PiSeries
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pi.F64.P3.Kernel

open Mathri.IR Mathri.F64 Mathri.Pi.Mod1D Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

def w0 : Nat := 0x400921fb54442d18
def w1 : Nat := 0xc014abbce625bd4c
def w2 : Nat := 0x400466bc6774fa1b
def w3 : Nat := 0xbfe32d2cce0dc92f
def w4 : Nat := 0x3fb5078320c69275
def w5 : Nat := 0xbf7e3060c976d842
def w6 : Nat := 0x3f3e898a649996e7
def w7 : Nat := 0xbef62141607e78e3

variable (nf : Bool)

/-- The polynomial on `s`, `s²`. -/
def qF (s s2 : Binary64) : Binary64 :=
  fmaN nf (s2 * s2)
    (fmaN nf s2 (fmaN nf s (f64w w7) (f64w w6)) (fmaN nf s (f64w w5) (f64w w4)))
    (fmaN nf s2 (fmaN nf s (f64w w3) (f64w w2)) (fmaN nf s (f64w w1) (f64w w0)))

/-- The kernel of `sinpi`. -/
def kS (t kf : Binary64) : Binary64 := flipD (t * qF nf (t * t) (t * t * (t * t))) (sgW kf)

/-- The kernel of `cospi`: the sign goes to the polynomial, and `+ 0` keeps a zero `+0`. -/
def kC (t kf : Binary64) : Binary64 :=
  fmaN nf t (flipD (qF nf (t * t) (t * t * (t * t))) (sgW kf)) (f64w 0)

/-- The polynomial, in the context `[t, …]`. -/
def qIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "q with sin(pi*t) = t*q, a polynomial in s = t^2.") <|
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "s2" (.mul64 (v# 0) (v# 0)) <|
  fmaNIR nf (.mul64 (v# 0) (v# 0))
    (fmaNIR nf (v# 0) (fmaNIR nf (v# 1) (.f64 w7) (.f64 w6)) (fmaNIR nf (v# 1) (.f64 w5) (.f64 w4)))
    (fmaNIR nf (v# 0) (fmaNIR nf (v# 1) (.f64 w3) (.f64 w2)) (fmaNIR nf (v# 1) (.f64 w1) (.f64 w0)))

def kSIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "q" (qIR nf) <|
  .note (.rem "\nAdd the sign (-1)^K, from the low bit of kf.") <|
  (flipIR (.mul64 (v# 1) (v# 0)) (v# 2))

def kCIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "q" (qIR nf) <|
  .note (.rem "\nThe sign (-1)^K, from the low bit of kf, goes to q; + 0 keeps a zero +0.") <|
  (fmaNIR nf (v# 1) (flipIR (v# 0) (v# 2)) (.f64 0))

theorem kSIR_eval {Γ : List Ty} : KerIR (kSIR nf (Γ := Γ)) (kS nf) := fun t kf ρ => by
  simp only [kSIR, qIR, flipIR, Exp.evalP, Env.get, fmaNIR_eval]; rfl

theorem kCIR_eval {Γ : List Ty} : KerIR (kCIR nf (Γ := Γ)) (kC nf) := fun t kf ρ => by
  simp only [kCIR, qIR, flipIR, Exp.evalP, Env.get, fmaNIR_eval]; rfl

/-! ## Values -/

private theorem d0 : Fin64 (f64w w0) ∧ val (f64w w0) = 884279719003555 / 2 ^ 48 := by
  have h := of_decodes (w := w0) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d1 : Fin64 (f64w w1) ∧ val (f64w w1) = -1454581834411859 / 2 ^ 48 := by
  have h := of_decodes (w := w1) (q := -1454581834411859 / 2 ^ 48) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d2 : Fin64 (f64w w2) ∧ val (f64w w2) = 5742458909817371 / 2 ^ 51 := by
  have h := of_decodes (w := w2) (q := 5742458909817371 / 2 ^ 51) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d3 : Fin64 (f64w w3) ∧ val (f64w w3) = -5397695016323375 / 2 ^ 53 := by
  have h := of_decodes (w := w3) (q := -5397695016323375 / 2 ^ 53) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d4 : Fin64 (f64w w4) ∧ val (f64w w4) = 5919234282918517 / 2 ^ 56 := by
  have h := of_decodes (w := w4) (q := 5919234282918517 / 2 ^ 56) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d5 : Fin64 (f64w w5) ∧ val (f64w w5) = -4248720778161185 / 2 ^ 59 := by
  have h := of_decodes (w := w5) (q := -4248720778161185 / 2 ^ 59) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d6 : Fin64 (f64w w6) ∧ val (f64w w6) = 8595476787599079 / 2 ^ 64 := by
  have h := of_decodes (w := w6) (q := 8595476787599079 / 2 ^ 64) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d7 : Fin64 (f64w w7) ∧ val (f64w w7) = -6229014163126499 / 2 ^ 68 := by
  have h := of_decodes (w := w7) (q := -6229014163126499 / 2 ^ 68) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The exact polynomial at `S`. -/
noncomputable def Q (S : ℝ) : ℝ :=
  S * S * (S * S) * (S * S * (S * (-6229014163126499 / 2 ^ 68) + (8595476787599079 / 2 ^ 64)) + (S * (-4248720778161185 / 2 ^ 59) + (5919234282918517 / 2 ^ 56))) +
    (S * S * (S * (-5397695016323375 / 2 ^ 53) + (5742458909817371 / 2 ^ 51)) + (S * (-1454581834411859 / 2 ^ 48) + (884279719003555 / 2 ^ 48)))

/-! ## Errors -/

variable {nf : Bool}

/-- **The polynomial**, within `8.44·2^-53`, and at most 4. -/
private theorem q_near {s : Binary64} {S : ℝ} (hs : Near s S (2 ^ (-56 : ℤ))) (h0 : 0 ≤ S)
    (h4 : S ≤ 1 / 4) : Near (qF nf s (s * s)) (Q S) (844 / 100 / 2 ^ 53) ∧ |Q S| ≤ 35 / 10 := by
  have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h4
  have aS2 : |S * S| ≤ 1 / 16 := (pm aS aS).trans (by norm_num)
  have aS4 : |S * S * (S * S)| ≤ 1 / 256 := (pm aS2 aS2).trans (by norm_num)
  have h2 : Near (s * s) (S * S) (3 / 2 ^ 57) :=
    Near.mul (1 / 4) (1 / 4) (-3) hs hs aS aS (by norm_num) (by norm_num) (by norm_num)
  have h4' : Near (s * s * (s * s)) (S * S * (S * S)) (1 / 2 ^ 58) :=
    Near.mul (1 / 16) (1 / 16) (-7) h2 h2 aS2 aS2 (by norm_num) (by norm_num) (by norm_num)
  -- the magnitudes, by the signs of the coefficients
  have m1 : |S * (-1454581834411859 / 2 ^ 48) + (884279719003555 / 2 ^ 48)| ≤ 315 / 100 := by
    rw [abs_le]; constructor <;> linarith only [h0, h4]
  have m2 : |S * (-5397695016323375 / 2 ^ 53) + (5742458909817371 / 2 ^ 51)| ≤ 256 / 100 := by
    rw [abs_le]; constructor <;> linarith only [h0, h4]
  have m3 := bnd aS (B := (-4248720778161185 / 2 ^ 59)) (C := (5919234282918517 / 2 ^ 56)) (b := 74 / 10000) (c := 83 / 1000) (M := 85 / 1000)
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)
  have m4 := bnd aS (B := (-6229014163126499 / 2 ^ 68)) (C := (8595476787599079 / 2 ^ 64)) (b := 22 / 1000000) (c := 47 / 100000) (M := 48 / 100000)
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)
  have m5 := bnd aS2 m2 m1 (M := 331 / 100) (by norm_num)
  have m6 := bnd aS2 m4 m3 (M := 86 / 1000) (by norm_num)
  have m7 := bnd aS4 m6 m5 (M := 35 / 10) (by norm_num)
  have n1 := Near.fmaN nf (e := 365 / 100 / 2 ^ 53) (1 / 4) (517 / 100) _ 1 2 hs (Near.of_val d1)
    (Near.of_val d0) aS (by norm_num [abs_le]) m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n2 := Near.fmaN nf (e := 221 / 100 / 2 ^ 53) (1 / 4) (6 / 10) _ (-2) 2 hs (Near.of_val d3)
    (Near.of_val d2) aS (by norm_num [abs_le]) m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n3 := Near.fmaN nf (e := 1 / 2 ^ 56) (1 / 4) (74 / 10000) _ (-9) (-3) hs (Near.of_val d5)
    (Near.of_val d4) aS (by norm_num [abs_le]) m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n4 := Near.fmaN nf (e := 1 / 2 ^ 63) (1 / 4) (22 / 1000000) _ (-17) (-10) hs (Near.of_val d7)
    (Near.of_val d6) aS (by norm_num [abs_le]) m4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n5 := Near.fmaN nf (e := 64 / 10 / 2 ^ 53) (1 / 16) (256 / 100) _ (-2) 2 h2 n2 n1 aS2 m2 m5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n6 := Near.fmaN nf (e := 1 / 2 ^ 55) (1 / 16) (48 / 100000) _ (-14) (-3) h2 n4 n3 aS2 m4 m6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Near.fmaN nf (1 / 256) (86 / 1000) _ (-11) 2 h4' n6 n5 aS4 m6 m7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), m7⟩

/-! ## Against `sin(πt)` -/

open Mathri.Real.PiSeries Mathri.Poly

/-- `c0, …, c7`, and the series of `sin(πt)/t`, in units of `2^-120`. -/
def CI : List ℤ := [4175892906503776196043395420158689280,
    -6869068501417607255135458806531620864,
    3389749435622214432190931099453489152,
    -796559188432438394032910176878592000,
    109190599929325560862627175933673472,
    -9796883104423934241435443915653120,
    619369376923247362845469461970944,
    -28052985863942042881597588373504]

/-- The magnitudes `π^(2i+1)/(2i+1)!` in the same units. -/
def TI : List ℤ := [4175892906503776358826876457663557747,
    6869068501417917449453903466294907457,
    3389749435648928163667557634163033624,
    796559189254067405305494254210179249,
    109190612222084930548964197629876469,
    9796983154043008565815403568745825,
    619822743939366558768220922062022,
    29130501340377403666150878686412,
    1057009280275471630846061252183,
    30503694282453480086343827554,
    716808084141874219353272627,
    13981447079017930996217024,
    229985586041122215530777]

theorem CI_ev (S : ℝ) : ev CI S / 2 ^ 120 = Q S := by
  unfold Q
  simp only [CI, ev]
  push_cast
  ring

private theorem TI_ok : tayOK 120 1 TI = true := by decide +kernel

/-! The polynomial against `sin(πt)/t`, and a lower bound of `sin(πt)/t`, on each piece. -/

private theorem V_0 : ∀ S ∈ Set.Icc (0 : ℝ) (3 / 128),
    3021 / 1000 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_0 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 3 / 128) :
    |Q S - tay 1 1 13 S| ≤ 819 / 100 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 6) (a := 6) (E := 12084 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem V_1 : ∀ S ∈ Set.Icc (3 / 128 : ℝ) (17 / 256),
    351 / 125 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_1 {S : ℝ} (h0 : 3 / 128 ≤ S) (h1 : S ≤ 17 / 256) :
    |Q S - tay 1 1 13 S| ≤ 7421 / 1000 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 23) (a := 11) (E := 10949 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem V_2 : ∀ S ∈ Set.Icc (17 / 256 : ℝ) (15 / 128),
    2569 / 1000 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_2 {S : ℝ} (h0 : 17 / 256 ≤ S) (h1 : S ≤ 15 / 128) :
    |Q S - tay 1 1 13 S| ≤ 6539 / 1000 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 47) (a := 13) (E := 9648 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem V_3 : ∀ S ∈ Set.Icc (15 / 128 : ℝ) (11 / 64),
    93 / 40 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_3 {S : ℝ} (h0 : 15 / 128 ≤ S) (h1 : S ≤ 11 / 64) :
    |Q S - tay 1 1 13 S| ≤ 1003 / 200 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 74) (a := 14) (E := 7400 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem V_4 : ∀ S ∈ Set.Icc (11 / 64 : ℝ) (53 / 256),
    87 / 40 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_4 {S : ℝ} (h0 : 11 / 64 ≤ S) (h1 : S ≤ 53 / 256) :
    |Q S - tay 1 1 13 S| ≤ 2121 / 500 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 97) (a := 9) (E := 6259 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem V_5 : ∀ S ∈ Set.Icc (53 / 256 : ℝ) (1 / 4),
    1999 / 1000 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem ap_5 {S : ℝ} (h0 : 53 / 256 ≤ S) (h1 : S ≤ 1 / 4) :
    |Q S - tay 1 1 13 S| ≤ 61 / 20 / 2 ^ 53 := by
  rw [← CI_ev]
  refine (fit (M := 120) (C := CI) (Ts := TI) (b := 117) (a := 11) (E := 4500 * 10 ^ 17) TI_ok
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])).trans ?_
  norm_num

private theorem rem_le : Real.pi ^ (2 * 12 + 3) * (1 / 4) ^ (12 + 1) / ((2 * 12 + 3).factorial : ℝ) ≤ 1 / 2 ^ 70 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 12 + 3)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- `ε`. -/
noncomputable def ε : ℝ := 788 / 100 / 2 ^ 53

/-- A value near `t·q'`, `q'` the signed polynomial, is near the signed `sin(πt)`: on a piece where
the polynomial is within `E·2^-53` of `sin(πt)/t`, at least `V`. -/
private theorem core_piece {t : Binary64} {σ y E V : ℝ} (ft : Fin64 t) (h2 : |val t| ≤ 1 / 2) (hσ : |σ| = 1)
    (hy : |y - σ * (val t * val (qF nf (t * t) (t * t * (t * t))))| ≤
      2 / 2 ^ 53 * |val t * val (qF nf (t * t) (t * t * (t * t)))| + |val t| * (1 / 2 ^ 70))
    (ha : |Q (val t * val t) - tay 1 1 13 (val t * val t)| ≤ E / 2 ^ 53)
    (hV : V ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * (val t * val t))) (_hV0 : 1 ≤ V) (_hE : 0 ≤ E)
    (hEV : E + 846 / 100 ≤ 586 / 100 * V) :
    |y - σ * Real.sin (Real.pi * val t)| ≤ ε * |Real.sin (Real.pi * val t)| := by
  set T := val t
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS4 : T * T ≤ 1 / 4 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg hS0] at this
  obtain ⟨⟨-, hq⟩, -⟩ := q_near (nf := nf) (sq_near ft h2) hS0 hS4
  have hs := sin_tay 12 h2
  have hr := rem_le
  have hT0 := abs_nonneg T
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * T)
  rw [abs_mul, abs_of_pos Real.pi_pos, show (Real.pi * T) ^ 2 = Real.pi ^ 2 * (T * T) by ring] at hL
  have hVT : V * |T| ≤ |Real.sin (Real.pi * T)| := by
    have := mul_le_mul_of_nonneg_right hV hT0; linarith only [this, hL]
  set S := T * T
  set q := val (qF nf (t * t) (t * t * (t * t)))
  set F := |Real.sin (Real.pi * T)|
  have e0 : |T * q - Real.sin (Real.pi * T)| ≤ |T| * ((E + 8441 / 1000) / 2 ^ 53) := by
    rw [show T * q - Real.sin (Real.pi * T) =
      T * (q - Q S) + T * (Q S - tay 1 1 13 S) + (T * tay 1 1 (12 + 1) S - Real.sin (Real.pi * T)) by ring]
    have k1 : |T * (q - Q S)| ≤ |T| * (844 / 100 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq hT0
    have k2 : |T * (Q S - tay 1 1 13 S)| ≤ |T| * (E / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha hT0
    have k3 := hs.trans (mul_le_mul_of_nonneg_left hr hT0)
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3).trans ?_)
    linarith only [hT0]
  have e2 := abs_le_of_sub e0
  have e1 : |σ * (T * q) - σ * Real.sin (Real.pi * T)| = |T * q - Real.sin (Real.pi * T)| := by
    rw [← mul_sub, abs_mul, hσ, one_mul]
  have h3 := abs_sub_le y (σ * (T * q)) (σ * Real.sin (Real.pi * T))
  rw [e1] at h3
  have h4 : |T| * ((E + 845 / 100) / 2 ^ 53) ≤ 586 / 100 / 2 ^ 53 * F := by
    have k1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEV (by norm_num : (0 : ℝ) ≤ 2 ^ 53)) hT0
    have k2 := mul_le_mul_of_nonneg_left hVT (by norm_num : (0 : ℝ) ≤ 586 / 100 / 2 ^ 53)
    linarith only [k1, k2, hT0]
  have h5 : |T| * ((E + 8441 / 1000) / 2 ^ 53) ≤ 586 / 100 / 2 ^ 53 * F := by linarith only [h4, hT0]
  have hF : 0 ≤ F := abs_nonneg _
  have h6 : |T| * (1 / 2 ^ 70) ≤ |T| * ((E + 845 / 100) / 2 ^ 53) - |T| * ((E + 8441 / 1000) / 2 ^ 53) := by
    linarith only [hT0]
  unfold ε
  linarith only [h3, hy, e2, e0, h4, h5, h6, hF]

private theorem core {t : Binary64} {σ y : ℝ} (ft : Fin64 t) (h2 : |val t| ≤ 1 / 2) (hσ : |σ| = 1)
    (hy : |y - σ * (val t * val (qF nf (t * t) (t * t * (t * t))))| ≤
      2 / 2 ^ 53 * |val t * val (qF nf (t * t) (t * t * (t * t)))| + |val t| * (1 / 2 ^ 70)) :
    |y - σ * Real.sin (Real.pi * val t)| ≤ ε * |Real.sin (Real.pi * val t)| := by
  have hS : val t * val t ≤ 1 / 4 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg (mul_self_nonneg _)] at this
  rcases le_total (val t * val t) (3 / 128) with g1 | g1
  · exact core_piece (E := 819 / 100) (V := 3021 / 1000) ft h2 hσ hy (ap_0 (mul_self_nonneg _) g1) (V_0 _ ⟨(mul_self_nonneg _), g1⟩) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (val t * val t) (17 / 256) with g2 | g2
  · exact core_piece (E := 7421 / 1000) (V := 351 / 125) ft h2 hσ hy (ap_1 g1 g2) (V_1 _ ⟨g1, g2⟩) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (val t * val t) (15 / 128) with g3 | g3
  · exact core_piece (E := 6539 / 1000) (V := 2569 / 1000) ft h2 hσ hy (ap_2 g2 g3) (V_2 _ ⟨g2, g3⟩) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (val t * val t) (11 / 64) with g4 | g4
  · exact core_piece (E := 1003 / 200) (V := 93 / 40) ft h2 hσ hy (ap_3 g3 g4) (V_3 _ ⟨g3, g4⟩) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total (val t * val t) (53 / 256) with g5 | g5
  · exact core_piece (E := 2121 / 500) (V := 87 / 40) ft h2 hσ hy (ap_4 g4 g5) (V_4 _ ⟨g4, g5⟩) (by norm_num) (by norm_num) (by norm_num)
  exact core_piece (E := 61 / 20) (V := 1999 / 1000) ft h2 hσ hy (ap_5 g5 hS) (V_5 _ ⟨g5, hS⟩) (by norm_num) (by norm_num) (by norm_num)

private theorem q_fin {t : Binary64} (ft : Fin64 t) (h2 : |val t| ≤ 1 / 2) :
    Fin64 (qF nf (t * t) (t * t * (t * t))) ∧ |val (qF nf (t * t) (t * t * (t * t)))| ≤ 6 := by
  have hS0 : 0 ≤ val t * val t := mul_self_nonneg _
  have hS4 : val t * val t ≤ 1 / 4 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg hS0] at this
  obtain ⟨hq, hQ⟩ := q_near (nf := nf) (sq_near ft h2) hS0 hS4
  exact ⟨hq.1, (hq.le hQ).trans (by norm_num)⟩

/-- `η` next to `t`. -/
private theorem tiny {T : ℝ} (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |T|) : η ≤ |T| * (1 / 2 ^ 80) := by
  have : η ≤ 1 / 2 ^ 300 := Mod1D.η_tiny
  have h3 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 80)
  refine this.trans (le_trans ?_ h3); norm_num

theorem kS_ok : SinKer (kS nf) ε := by
  intro t kf K ft h2 hlo hw
  obtain ⟨fq, hq⟩ := q_fin (nf := nf) ft h2
  have hz : |val t * val (qF nf (t * t) (t * t * (t * t)))| ≤ |val t| * 6 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have fr : Fin64 (t * qF nf (t * t) (t * t * (t * t))) := mul_fin ft fq
    (hz.trans ((by linarith only [h2] : |val t| * 6 ≤ 3).trans (by norm_num)))
  have hr := roundAt_err (val t * val (qF nf (t * t) (t * t * (t * t))))
  rw [← mul_val fr, u_val] at hr
  obtain ⟨fy, vy⟩ := flipD_spec fr (toNatBits_lt64 kf) hw
  refine ⟨fy, core (nf := nf) ft h2 (sgn_abs K) ?_⟩
  change |val (flipD _ (BitVec.ofNat 64 _ <<< 63)) - _| ≤ _
  rw [vy, ← mul_sub, abs_mul, sgn_abs, one_mul]
  have := tiny hlo
  linarith only [hr, this, abs_nonneg (val t * val (qF nf (t * t) (t * t * (t * t)))), abs_nonneg (val t)]

theorem kC_ok : CosKer (kC nf) ε := by
  refine ⟨fun {t kf K} ft h2 hlo hw => ?_, fun t kf ft h0 => ?_⟩
  · obtain ⟨fq, hq⟩ := q_fin (nf := nf) ft h2
    obtain ⟨fy, vy⟩ := flipD_spec fq (toNatBits_lt64 kf) hw
    obtain ⟨fz, vz⟩ := zero_val
    set q' := flipD (qF nf (t * t) (t * t * (t * t))) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) <<< 63)
    have hz : |val t * val q'| ≤ |val t| * 6 := by
      rw [abs_mul, vy, abs_mul, sgn_abs, one_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    have hz3 : |val t * val q'| ≤ 3 := hz.trans (by linarith only [h2])
    obtain ⟨ff, δ, hδ, -, hv⟩ := fmaN_round nf ft fy fz (hz3.trans (by norm_num))
      (by rw [vz, abs_zero]; positivity)
    refine ⟨ff, core (nf := nf) ft h2 (sgn_abs K) ?_⟩
    change |val (fmaN nf t q' (f64w 0)) - _| ≤ _
    rw [hv, vz, add_zero]
    have hr := roundAt_err (val t * val q' + δ)
    rw [u_val] at hδ hr
    have hη := tiny hlo
    have h3 := abs_add_le (val t * val q') δ
    have h4 := abs_sub_le (Model.roundAt fmt (val t * val q' + δ)) (val t * val q' + δ) (val t * val q')
    rw [show val t * val q' + δ - val t * val q' = δ by ring] at h4
    rw [show sgn K * (val t * val (qF nf (t * t) (t * t * (t * t)))) = val t * val q' by rw [vy]; ring]
    have hqa : |val t * val (qF nf (t * t) (t * t * (t * t)))| = |val t * val q'| := by
      rw [abs_mul, abs_mul, vy, abs_mul, sgn_abs, one_mul]
    rw [hqa]
    linarith only [hr, hδ, hη, h3, h4, hz, abs_nonneg (val t)]
  · unfold kC sgW
    rw [show bits64 kf = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) from rfl, shl63 _ (toNatBits_lt64 kf)]
    rcases zero_word ft h0 with e | e <;> rw [e] <;> split_ifs <;> cases nf <;> decide +kernel

end Mathri.Pi.F64.P3.Kernel
