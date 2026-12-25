/-
The kernel of the table-free binary64 `sinpi` and `cospi` within `2^26` ulps: on `|t| ≤ 1/2`, with
`s = t·t`,

    sin(πt) ≈ t·(c0 + c1·s + c2·s^2 + c3·s^3 + c4·s^4)

within `0.99·2^-27` relative, with FMA or without (`nf`): the polynomial's distance to `sin(πt)/t`,
bounded piece by piece (`Mathri.Real.PiSeries`), next to which the roundings are nothing.
-/
module

public import Mathri.Pi.F64.Mod1.Ker
import Mathri.F64.Err
import Mathri.F64.EFT
public import Mathri.Real.PiSeries

@[expose] public section

namespace Mathri.Pi.F64.P26.Kernel

open Mathri.IR Mathri.F64 Mathri.Pi.Mod1D Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

def w0 : Nat := 0x400921fb5206913e
def w1 : Nat := 0xc014abbc166e055a
def w2 : Nat := 0x4004668af4f33d50
def w3 : Nat := 0xbfe324ccacdea121
def w4 : Nat := 0x3fb3daff68fdcb77

variable (nf : Bool)

/-- The polynomial on `s`, `s²`. -/
def qF (s s2 : Binary64) : Binary64 :=
  fmaN nf s2 (fmaN nf s2 (f64w w4) (fmaN nf s (f64w w3) (f64w w2))) (fmaN nf s (f64w w1) (f64w w0))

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
  fmaNIR nf (v# 0) (fmaNIR nf (v# 0) (.f64 w4) (fmaNIR nf (v# 1) (.f64 w3) (.f64 w2)))
    (fmaNIR nf (v# 1) (.f64 w1) (.f64 w0))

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

private theorem d0 : Fin64 (f64w w0) ∧ val (f64w w0) = 3537118857218207 / 2 ^ 50 := by
  have h := of_decodes (w := w0) (q := 3537118857218207 / 2 ^ 50) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d1 : Fin64 (f64w w1) ∧ val (f64w w1) = -2909161926361773 / 2 ^ 49 := by
  have h := of_decodes (w := w1) (q := -2909161926361773 / 2 ^ 49) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d2 : Fin64 (f64w w2) ∧ val (f64w w2) = 358890408457173 / 2 ^ 47 := by
  have h := of_decodes (w := w2) (q := 358890408457173 / 2 ^ 47) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d3 : Fin64 (f64w w3) ∧ val (f64w w3) = -5388486049702177 / 2 ^ 53 := by
  have h := of_decodes (w := w3) (q := -5388486049702177 / 2 ^ 53) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d4 : Fin64 (f64w w4) ∧ val (f64w w4) = 5588815070481271 / 2 ^ 56 := by
  have h := of_decodes (w := w4) (q := 5588815070481271 / 2 ^ 56) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The exact polynomial at `S`. -/
noncomputable def Q (S : ℝ) : ℝ :=
  S * S * (S * S * (5588815070481271 / 2 ^ 56) + (S * (-5388486049702177 / 2 ^ 53) + 358890408457173 / 2 ^ 47)) +
    (S * (-2909161926361773 / 2 ^ 49) + 3537118857218207 / 2 ^ 50)

/-! ## Errors -/

variable {nf : Bool}

/-- **The polynomial**, within `2^-49`, and at most 5. -/
private theorem q_near {s : Binary64} {S : ℝ} (hs : Near s S (2 ^ (-56 : ℤ))) (h0 : 0 ≤ S)
    (h4 : S ≤ 1 / 4) : Near (qF nf s (s * s)) (Q S) (1 / 2 ^ 49) ∧ |Q S| ≤ 5 := by
  have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h4
  have aS2 : |S * S| ≤ 1 / 16 := (pm aS aS).trans (by norm_num)
  have h2 : Near (s * s) (S * S) (3 / 2 ^ 57) :=
    Near.mul (1 / 4) (1 / 4) (-3) hs hs aS aS (by norm_num) (by norm_num) (by norm_num)
  have b0 : |(3537118857218207 / 2 ^ 50 : ℝ)| ≤ 32 / 10 := by norm_num [abs_le]
  have b1 : |(-2909161926361773 / 2 ^ 49 : ℝ)| ≤ 52 / 10 := by norm_num [abs_le]
  have b2 : |(358890408457173 / 2 ^ 47 : ℝ)| ≤ 26 / 10 := by norm_num [abs_le]
  have b3 : |(-5388486049702177 / 2 ^ 53 : ℝ)| ≤ 6 / 10 := by norm_num [abs_le]
  have b4 : |(5588815070481271 / 2 ^ 56 : ℝ)| ≤ 1 / 10 := by norm_num [abs_le]
  have m1 := bnd aS b1 b0 (M := 45 / 10) (by norm_num)
  have m2 := bnd aS b3 b2 (M := 28 / 10) (by norm_num)
  have m3 := bnd aS2 b4 m2 (M := 29 / 10) (by norm_num)
  have m4 := bnd aS2 m3 m1 (M := 5) (by norm_num)
  have n1 := Near.fmaN nf (e := 1 / 2 ^ 50) (1 / 4) (52 / 10) _ 1 3 hs (Near.of_val d1)
    (Near.of_val d0) aS b1 m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n2 := Near.fmaN nf (e := 1 / 2 ^ 51) (1 / 4) (6 / 10) _ (-2) 2 hs (Near.of_val d3)
    (Near.of_val d2) aS b3 m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n3 := Near.fmaN nf (e := 1 / 2 ^ 50) (1 / 16) (1 / 10) _ (-7) 2 h2 (Near.of_val d4) n2 aS2 b4 m3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Near.fmaN nf (1 / 16) (29 / 10) _ (-2) 3 h2 n3 n1 aS2 m3 m4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), m4⟩

/-! ## Against `sin(πt)` -/

open Mathri.Real.PiSeries Mathri.Poly

/-- `c0, …, c4`, and the series of `sin(πt)/t`, in units of `2^-120`. -/
def CI : List ℤ := [4175892884313360745347863234654240768,
    -6869064387145663883209868548195221504,
    3389624071843100867263137878498082816,
    -795200184828881807794452456072544256,
    103095441280459015841541922735783936]

/-- The magnitudes `π^(2i+1)/(2i+1)!` in the same units. -/
def TI : List ℤ := [4175892906503776358826876457663557747,
    6869068501417917449453903466294907457,
    3389749435648928163667557634163033624,
    796559189254067405305494254210179249,
    109190612222084930548964197629876469,
    9796983154043008565815403568745825,
    619822743939366558768220922062022,
    29130501340377403666150878686412,
    1057009280275471630846061252183]

/-- The first four of them. -/
def T4 : List ℤ := TI.take 4

theorem CI_ev (S : ℝ) : ev CI S / 2 ^ 120 = Q S := by
  unfold Q
  simp only [CI, ev]
  push_cast
  ring

/-- The distance of the polynomial, relative. -/
noncomputable def κ : ℝ := 989 / 1000 / 2 ^ 27

/-- **The polynomial against `sin(πt)/t`**, in five pieces. -/
theorem approx {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) :
    |Q S - tay 1 1 9 S| ≤ κ * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  rw [← CI_ev]
  rcases le_total S (17 / 256) with g1 | g1
  · exact fitRel (M := 120) (C := CI) (Ts := TI) (T4 := T4) (b := 17) (a := 17) (E := 26600 * 10 ^ 24)
      (V := 3728 * 10 ^ 33) (R := 239 * 10 ^ 33) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by unfold κ; norm_num) (by unfold κ; norm_num) (S := S) (by norm_num; linarith only [h0]) (by norm_num; linarith only [g1])
  rcases le_total S (33 / 256) with g2 | g2
  · exact fitRel (M := 120) (C := CI) (Ts := TI) (T4 := T4) (b := 50) (a := 16) (E := 23899 * 10 ^ 24)
      (V := 3340 * 10 ^ 33) (R := 211 * 10 ^ 33) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by unfold κ; norm_num) (by unfold κ; norm_num) (S := S) (by norm_num; linarith only [g1]) (by norm_num; linarith only [g2])
  rcases le_total S (54 / 256) with g3 | g3
  · exact fitRel (M := 120) (C := CI) (Ts := TI) (T4 := T4) (b := 87) (a := 21) (E := 19800 * 10 ^ 24)
      (V := 2865 * 10 ^ 33) (R := 256 * 10 ^ 33) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by unfold κ; norm_num) (by unfold κ; norm_num) (S := S) (by norm_num; linarith only [g2]) (by norm_num; linarith only [g3])
  rcases le_total S (62 / 256) with g4 | g4
  · exact fitRel (M := 120) (C := CI) (Ts := TI) (T4 := T4) (b := 116) (a := 8) (E := 16400 * 10 ^ 24)
      (V := 2695 * 10 ^ 33) (R := 94 * 10 ^ 33) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by unfold κ; norm_num) (by unfold κ; norm_num) (S := S) (by norm_num; linarith only [g3]) (by norm_num; linarith only [g4])
  exact fitRel (M := 120) (C := CI) (Ts := TI) (T4 := T4) (b := 126) (a := 2) (E := 14199 * 10 ^ 24)
      (V := 2654 * 10 ^ 33) (R := 26 * 10 ^ 33) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by unfold κ; norm_num) (by unfold κ; norm_num) (S := S) (by norm_num; linarith only [g4]) (by norm_num; linarith only [h1])

private theorem rem_le : Real.pi ^ (2 * 8 + 3) * (1 / 4) ^ (8 + 1) / ((2 * 8 + 3).factorial : ℝ) ≤ 1 / 2 ^ 43 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 8 + 3)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- `ε`. -/
noncomputable def ε : ℝ := 99 / 100 / 2 ^ 27

/-- A value near `t·q'`, `q'` the signed polynomial, is near the signed `sin(πt)`. -/
private theorem core {t : Binary64} {σ y : ℝ} (ft : Fin64 t) (h2 : |val t| ≤ 1 / 2) (hσ : |σ| = 1)
    (hy : |y - σ * (val t * val (qF nf (t * t) (t * t * (t * t))))| ≤ |val t| * (1 / 2 ^ 48)) :
    |y - σ * Real.sin (Real.pi * val t)| ≤ ε * |Real.sin (Real.pi * val t)| := by
  set T := val t
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS4 : T * T ≤ 1 / 4 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg hS0] at this
  obtain ⟨⟨-, hq⟩, -⟩ := q_near (nf := nf) (sq_near ft h2) hS0 hS4
  have ha := approx hS0 hS4
  have hs := sin_tay 8 h2
  have hr := rem_le
  have hT0 := abs_nonneg T
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * T)
  rw [abs_mul, abs_of_pos Real.pi_pos, show (Real.pi * T) ^ 2 = Real.pi ^ 2 * (T * T) by ring] at hL
  -- `2|T| ≤ |sin(πT)|`
  have hJ : 2 * |T| ≤ |Real.sin (Real.pi * T)| := by
    have e : |Real.sin (Real.pi * T)| = |Real.sin (Real.pi * |T|)| := by
      rcases abs_choice T with h | h <;> rw [h]
      rw [mul_neg, Real.sin_neg, abs_neg]
    rw [e]
    have := Real.mul_le_sin (x := Real.pi * |T|) (by positivity)
      (by have := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le; linarith only [this])
    rw [show 2 / Real.pi * (Real.pi * |T|) = 2 * |T| by field_simp] at this
    exact this.trans (le_abs_self _)
  set S := T * T
  set q := val (qF nf (t * t) (t * t * (t * t)))
  have e1 : |σ * (T * q) - σ * Real.sin (Real.pi * T)| ≤ |T| * (1 / 2 ^ 49) +
      |T| * (κ * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S))) + |T| * (1 / 2 ^ 43) := by
    rw [← mul_sub, abs_mul, hσ, one_mul, show T * q - Real.sin (Real.pi * T) =
      T * (q - Q S) + T * (Q S - tay 1 1 9 S) + (T * tay 1 1 (8 + 1) S - Real.sin (Real.pi * T)) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq hT0
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha hT0
    · exact hs.trans (mul_le_mul_of_nonneg_left hr hT0)
  have h3 := abs_sub_le y (σ * (T * q)) (σ * Real.sin (Real.pi * T))
  have hκ : 0 ≤ κ := by unfold κ; norm_num
  have h4 := mul_le_mul_of_nonneg_left hL hκ
  have h5 : |T| * (κ * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S))) =
    κ * (Real.pi * |T| * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by ring
  rw [h5] at e1
  have h6 : κ + 1 / 2 ^ 43 = ε - (1 / 1000 / 2 ^ 27 - 1 / 2 ^ 43) := by unfold κ ε; norm_num
  have h7 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000 / 2 ^ 27 - 1 / 2 ^ 43) (abs_nonneg (Real.sin (Real.pi * T)))
  have h8 : κ * |Real.sin (Real.pi * T)| + 1 / 2 ^ 43 * |Real.sin (Real.pi * T)| =
      ε * |Real.sin (Real.pi * T)| - (1 / 1000 / 2 ^ 27 - 1 / 2 ^ 43) * |Real.sin (Real.pi * T)| := by
    rw [← add_mul, h6]; ring
  linarith only [h3, hy, e1, h4, h7, h8, hJ, hT0]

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
  have h3 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [hr, this, h3, abs_nonneg (val t)]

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
    linarith only [hr, hδ, hη, h3, h4, hz, abs_nonneg (val t)]
  · unfold kC sgW
    rw [show bits64 kf = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) from rfl, shl63 _ (toNatBits_lt64 kf)]
    rcases zero_word ft h0 with e | e <;> rw [e] <;> split_ifs <;> cases nf <;> decide +kernel

end Mathri.Pi.F64.P26.Kernel
