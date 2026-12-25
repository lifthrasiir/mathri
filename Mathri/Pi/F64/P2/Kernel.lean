/-
The kernel of the table-free binary64 `sinpi` and `cospi` within `2^2` ulps: on `|t| ≤ 1/2`, with
`s = t·t`,

    q  = c1 + c2·s + … + c8·s^7             (Estrin)
    q1 = c0 + s·q                           c0 = RN(π - 2)
    sin(πt) ≈ 2t + t·q1

`2t` is exact and `|t·q1|` at most 0.37 of the result, so that the last addition rounds nearly alone:
within `3.85·2^-53` relative (`kS_ok`, `kC_ok`), with FMA or without (`nf`).
-/
module

public import Mathri.Pi.F64.Mod1.Ker
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
public import Mathri.Real.PiSeries
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pi.F64.P2.Kernel

open Mathri.IR Mathri.F64 Mathri.Pi.Mod1D Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The programs -/

def w0 : Nat := 0x3ff243f6a8885a31
def w1 : Nat := 0xc014abbce625be5c
def w2 : Nat := 0x400466bc6775acf5
def w3 : Nat := 0xbfe32d2cce632aa8
def w4 : Nat := 0x3fb50783488d0a5f
def w5 : Nat := 0xbf7e3074f55a24ad
def w6 : Nat := 0x3f3e8f3b70b9d426
def w7 : Nat := 0xbef6f84cefd03a65
def w8 : Nat := 0x3ea9e54c3c672f7d

variable (nf : Bool)

/-- `q` on `s`, `s²`. -/
def qF (s s2 : Binary64) : Binary64 :=
  fmaN nf (s2 * s2)
    (fmaN nf s2 (fmaN nf s (f64w w8) (f64w w7)) (fmaN nf s (f64w w6) (f64w w5)))
    (fmaN nf s2 (fmaN nf s (f64w w4) (f64w w3)) (fmaN nf s (f64w w2) (f64w w1)))

/-- `q1` on `t`. -/
def q1F (t : Binary64) : Binary64 :=
  fmaN nf (t * t) (qF nf (t * t) (t * t * (t * t))) (f64w w0)

/-- The kernel of `sinpi`. -/
def kS (t kf : Binary64) : Binary64 := flipD (fmaN nf t (q1F nf t) (t + t)) (sgW kf)

/-- The kernel of `cospi`: the sign goes to `q1` and to 2, and `2t + 0` keeps a zero `+0`. -/
def kC (t kf : Binary64) : Binary64 :=
  fmaN nf t (flipD (q1F nf t) (sgW kf))
    (fmaN nf t (flipD (f64w 0x4000000000000000) (sgW kf)) (f64w 0))

/-- `q1`, in the context `[t, …]`. -/
def q1IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "q1 with sin(pi*t) = 2*t + t*q1, a polynomial in s = t^2.") <|
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "s2" (.mul64 (v# 0) (v# 0)) <|
  fmaNIR nf (v# 1)
    (fmaNIR nf (.mul64 (v# 0) (v# 0))
      (fmaNIR nf (v# 0) (fmaNIR nf (v# 1) (.f64 w8) (.f64 w7)) (fmaNIR nf (v# 1) (.f64 w6) (.f64 w5)))
      (fmaNIR nf (v# 0) (fmaNIR nf (v# 1) (.f64 w4) (.f64 w3)) (fmaNIR nf (v# 1) (.f64 w2) (.f64 w1))))
    (.f64 w0)

def kSIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "q1" (q1IR nf) <|
  .note (.rem "\nAdd the sign (-1)^K, from the low bit of kf.") <|
  (flipIR (fmaNIR nf (v# 1) (v# 0) (.add64 (v# 1) (v# 1))) (v# 2))

def kCIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "q1" (q1IR nf) <|
  .note (.rem "\nThe sign (-1)^K, from the low bit of kf, goes to both terms; 2*t + 0 keeps a zero +0.") <|
  (fmaNIR nf (v# 1) (flipIR (v# 0) (v# 2))
    (fmaNIR nf (v# 1) (flipIR (.f64 0x4000000000000000) (v# 2)) (.f64 0)))

theorem kSIR_eval {Γ : List Ty} : KerIR (kSIR nf (Γ := Γ)) (kS nf) := fun t kf ρ => by
  simp only [kSIR, q1IR, flipIR, Exp.evalP, Env.get, fmaNIR_eval]; rfl

theorem kCIR_eval {Γ : List Ty} : KerIR (kCIR nf (Γ := Γ)) (kC nf) := fun t kf ρ => by
  simp only [kCIR, q1IR, flipIR, Exp.evalP, Env.get, fmaNIR_eval]; rfl

/-! ## Values -/

private theorem d0 : Fin64 (f64w w0) ∧ val (f64w w0) = 5141276249315889 / 2 ^ 52 := by
  have h := of_decodes (w := w0) (q := 5141276249315889 / 2 ^ 52) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d1 : Fin64 (f64w w1) ∧ val (f64w w1) = -1454581834411927 / 2 ^ 48 := by
  have h := of_decodes (w := w1) (q := -1454581834411927 / 2 ^ 48) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d2 : Fin64 (f64w w2) ∧ val (f64w w2) = 5742458909863157 / 2 ^ 51 := by
  have h := of_decodes (w := w2) (q := 5742458909863157 / 2 ^ 51) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d3 : Fin64 (f64w w3) ∧ val (f64w w3) = -674711877739861 / 2 ^ 50 := by
  have h := of_decodes (w := w3) (q := -674711877739861 / 2 ^ 50) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d4 : Fin64 (f64w w4) ∧ val (f64w w4) = 5919234950236767 / 2 ^ 56 := by
  have h := of_decodes (w := w4) (q := 5919234950236767 / 2 ^ 56) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d5 : Fin64 (f64w w5) ∧ val (f64w w5) = -8497528191984813 / 2 ^ 60 := by
  have h := of_decodes (w := w5) (q := -8497528191984813 / 2 ^ 60) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d6 : Fin64 (f64w w6) ∧ val (f64w w6) = 4300867379194387 / 2 ^ 63 := by
  have h := of_decodes (w := w6) (q := 4300867379194387 / 2 ^ 63) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d7 : Fin64 (f64w w7) ∧ val (f64w w7) = -6465458812238437 / 2 ^ 68 := by
  have h := of_decodes (w := w7) (q := -6465458812238437 / 2 ^ 68) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem d8 : Fin64 (f64w w8) ∧ val (f64w w8) = 7288990011436925 / 2 ^ 73 := by
  have h := of_decodes (w := w8) (q := 7288990011436925 / 2 ^ 73) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The exact `q` at `S`. -/
noncomputable def Q (S : ℝ) : ℝ :=
  S * S * (S * S) * (S * S * (S * (7288990011436925 / 2 ^ 73) + -6465458812238437 / 2 ^ 68) +
      (S * (4300867379194387 / 2 ^ 63) + -8497528191984813 / 2 ^ 60)) +
    (S * S * (S * (5919234950236767 / 2 ^ 56) + -674711877739861 / 2 ^ 50) +
      (S * (5742458909863157 / 2 ^ 51) + -1454581834411927 / 2 ^ 48))

/-! ## Errors -/

variable {nf : Bool}

/-- The error of `q`. -/
private noncomputable abbrev eq : ℝ := 1301 / 100 / 2 ^ 53

set_option maxHeartbeats 1000000 in
/-- **`q`**, within `13.01·2^-53`. -/
private theorem q_near {s : Binary64} {S : ℝ} (hs : Near s S (2 ^ (-56 : ℤ))) (h0 : 0 ≤ S)
    (h4 : S ≤ 1 / 4) : Near (qF nf s (s * s)) (Q S) eq := by
  have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h4
  have aS2 : |S * S| ≤ 1 / 16 := (pm aS aS).trans (by norm_num)
  have aS4 : |S * S * (S * S)| ≤ 1 / 256 := (pm aS2 aS2).trans (by norm_num)
  have h2 : Near (s * s) (S * S) (3 / 2 ^ 57) :=
    Near.mul (1 / 4) (1 / 4) (-3) hs hs aS aS (by norm_num) (by norm_num) (by norm_num)
  have h4 : Near (s * s * (s * s)) (S * S * (S * S)) (1 / 2 ^ 58) :=
    Near.mul (1 / 16) (1 / 16) (-7) h2 h2 aS2 aS2 (by norm_num) (by norm_num) (by norm_num)
  have b1 : |(-1454581834411927 / 2 ^ 48 : ℝ)| ≤ 5168 / 1000 := by norm_num [abs_le]
  have b2 : |(5742458909863157 / 2 ^ 51 : ℝ)| ≤ 2551 / 1000 := by norm_num [abs_le]
  have b3 : |(-674711877739861 / 2 ^ 50 : ℝ)| ≤ 6 / 10 := by norm_num [abs_le]
  have b4 : |(5919234950236767 / 2 ^ 56 : ℝ)| ≤ 83 / 1000 := by norm_num [abs_le]
  have b5 : |(-8497528191984813 / 2 ^ 60 : ℝ)| ≤ 74 / 10000 := by norm_num [abs_le]
  have b6 : |(4300867379194387 / 2 ^ 63 : ℝ)| ≤ 467 / 1000000 := by norm_num [abs_le]
  have b7 : |(-6465458812238437 / 2 ^ 68 : ℝ)| ≤ 22 / 1000000 := by norm_num [abs_le]
  have b8 : |(7288990011436925 / 2 ^ 73 : ℝ)| ≤ 8 / 10000000 := by norm_num [abs_le]
  have m1 := bnd aS b2 b1 (M := 5806 / 1000) (by norm_num)
  have m2 := bnd aS b4 b3 (M := 621 / 1000) (by norm_num)
  have m3 := bnd aS b6 b5 (M := 752 / 100000) (by norm_num)
  have m4 := bnd aS b8 b7 (M := 23 / 1000000) (by norm_num)
  have m5 := bnd aS2 m2 m1 (M := 5846 / 1000) (by norm_num)
  have m6 := bnd aS2 m4 m3 (M := 753 / 100000) (by norm_num)
  have m7 := bnd aS4 m6 m5 (M := 5847 / 1000) (by norm_num)
  have n1 := Near.fmaN nf (e := 4825 / 1000 / 2 ^ 53) (1 / 4) (2551 / 1000) _ 0 3 hs (Near.of_val d2)
    (Near.of_val d1) aS b2 m1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n2 := Near.fmaN nf (e := 53 / 100 / 2 ^ 53) (1 / 4) (83 / 1000) _ (-5) 0 hs (Near.of_val d4)
    (Near.of_val d3) aS b4 m2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n3 := Near.fmaN nf (e := 3 / 2 ^ 61) (1 / 4) (467 / 1000000) _ (-12) (-6) hs (Near.of_val d6)
    (Near.of_val d5) aS b6 m3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n4 := Near.fmaN nf (e := 3 / 2 ^ 69) (1 / 4) (8 / 10000000) _ (-22) (-15) hs (Near.of_val d8)
    (Near.of_val d7) aS b8 m4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n5 := Near.fmaN nf (e := 9008 / 1000 / 2 ^ 53) (1 / 16) (621 / 1000) _ (-4) 3 h2 n2 n1 aS2 m2 m5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n6 := Near.fmaN nf (e := 3 / 2 ^ 60) (1 / 16) (23 / 1000000) _ (-19) (-6) h2 n4 n3 aS2 m4 m6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Near.fmaN nf (1 / 256) (753 / 100000) _ (-14) 3 h4 n6 n5 aS4 m6 m7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The exact `q1` at `S`. -/
noncomputable def G (S : ℝ) : ℝ := S * Q S + 5141276249315889 / 2 ^ 52

theorem Q_le {S : ℝ} (h0 : 0 ≤ S) (h4 : S ≤ 1 / 4) : |Q S| ≤ 5847 / 1000 := by
  have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h4
  have aS2 : |S * S| ≤ 1 / 16 := (pm aS aS).trans (by norm_num)
  have aS4 : |S * S * (S * S)| ≤ 1 / 256 := (pm aS2 aS2).trans (by norm_num)
  refine bnd aS4 (b := 753 / 100000) (bnd aS2 (b := 23 / 1000000)
      (bnd aS (b := 8 / 10000000) (c := 22 / 1000000) (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num))
      (bnd aS (b := 467 / 1000000) (c := 74 / 10000) (M := 752 / 100000) (by norm_num [abs_le])
        (by norm_num [abs_le]) (by norm_num)) (by norm_num))
    (bnd aS2 (b := 621 / 1000) (bnd aS (b := 83 / 1000) (c := 6 / 10) (by norm_num [abs_le])
        (by norm_num [abs_le]) (by norm_num))
      (bnd aS (b := 2551 / 1000) (c := 5168 / 1000) (M := 5806 / 1000) (by norm_num [abs_le])
        (by norm_num [abs_le]) (by norm_num)) (M := 5846 / 1000) (by norm_num)) (by norm_num)

/-- The error of `q1` at `S`. -/
noncomputable def E1 (S : ℝ) : ℝ := S * (1302 / 100 / 2 ^ 53) + 74 / 100 / 2 ^ 53 + 1 / 2 ^ 53 + |G S| / 2 ^ 53

set_option maxHeartbeats 1000000 in
theorem q1_spec {t : Binary64} (ft : Fin64 t) (h : |val t| ≤ 1 / 2) :
    Fin64 (q1F nf t) ∧ |val (q1F nf t) - G (val t * val t)| ≤ E1 (val t * val t) := by
  have hs := sq_near ft h
  set S := val t * val t
  have h0 : 0 ≤ S := mul_self_nonneg _
  have h4 : S ≤ 1 / 4 := by
    have := (pm h h).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg h0] at this
  have hq := q_near (nf := nf) hs h0 h4
  have hQ := Q_le h0 h4
  obtain ⟨f0, v0⟩ := d0
  -- the product
  have hsv : |val (t * t)| ≤ S + 2 ^ (-56 : ℤ) := by
    have := abs_le_of_sub hs.2; rwa [abs_of_nonneg h0] at this
  have hqv : |val (qF nf (t * t) (t * t * (t * t)))| ≤ 585 / 100 := by
    have := abs_le_of_sub hq.2; refine this.trans ?_
    have : eq ≤ 3 / 1000 := by norm_num
    linarith only [this, hQ]
  have hpe : |val (t * t) * val (qF nf (t * t) (t * t * (t * t))) - S * Q S| ≤
      S * eq + 585 / 100 * 2 ^ (-56 : ℤ) := by
    have := err_mul hs.2 hq.2 (le_of_eq (abs_of_nonneg h0)) hqv
    linarith only [this]
  have hpb : |val (t * t) * val (qF nf (t * t) (t * t * (t * t)))| < 2 ^ (1 : ℤ) := by
    refine (pm (hsv.trans (add_le_add h4 le_rfl)) hqv).trans_lt ?_; norm_num
  obtain ⟨ff, δ, -, hδ, hv⟩ := fmaN_round nf hs.1 hq.1 f0 (hpb.le.trans (by norm_num))
    (by rw [v0]; norm_num [abs_le])
  have hd := hδ 1 (by norm_num) hpb
  refine ⟨ff, ?_⟩
  change |val (fmaN nf (t * t) (qF nf (t * t) (t * t * (t * t))) (f64w w0)) - _| ≤ _
  rw [hv, v0]
  set P := val (t * t) * val (qF nf (t * t) (t * t * (t * t)))
  have hz : |P + δ + 5141276249315889 / 2 ^ 52 - G S| ≤ S * eq + 585 / 100 * 2 ^ (-56 : ℤ) + 2 ^ ((1 : ℤ) - 54) := by
    unfold G
    rw [show P + δ + 5141276249315889 / 2 ^ 52 - (S * Q S + 5141276249315889 / 2 ^ 52) = (P - S * Q S) + δ by ring]
    exact (abs_add_le _ _).trans (add_le_add hpe hd)
  have hr := roundAt_err (P + δ + 5141276249315889 / 2 ^ 52)
  have := err_rnd (by positivity) hr hz
  refine this.trans ?_
  have hη := η_le
  rw [u_eq]
  unfold E1 eq
  generalize |G S| = g
  norm_num at hη ⊢
  linarith only [hη, h4, h0]

/-! ## Against `sin(πt)` -/

open Mathri.Real.PiSeries Mathri.Poly

/-- The whole error, relative to `t`, but the approximation's. -/
noncomputable def W (S : ℝ) : ℝ :=
  E1 S + 1 / 2 ^ 53 * (|G S| + E1 S) + 1 / 2 ^ 53 * (|2 + G S| + E1 S + 1 / 2 ^ 50) + 1 / 2 ^ 70

/-- `ε`. -/
noncomputable def ε : ℝ := 385 / 100 / 2 ^ 53

/-- `2 + c0, c1, …, c8`, and the series of `sin(πt)/t`, in units of `2^-120`. -/
def CI : List ℤ := [4175892906503776491191300599511515136,
    -6869068501417928376056293942406152192,
    3389749435649241716164014796422774784,
    -796559189258190364209828211210584064,
    109190612239174534328356168607465472,
    -9796982988542230635899483206975488,
    619820311241912416454900883390464,
    -29117837897576314536362090954752,
    1025834146856706337728259686400]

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
    13981447079017930996217024]

theorem CI_ev (S : ℝ) : ev CI S / 2 ^ 120 = 2 + G S := by
  unfold G Q
  simp only [CI, ev]
  push_cast
  ring

private theorem TI_ok : tayOK 120 1 TI = true := by decide +kernel

/-- **The polynomial against `sin(πt)/t`**, above and below `S = 1/16`. -/
theorem approx {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 4) :
    |2 + G S - tay 1 1 12 S| ≤ (if S ≤ 1 / 16 then 91 / 100 else 48 / 100) / 2 ^ 53 := by
  rw [← CI_ev]
  split_ifs with h
  · have := fit (b := 16) (a := 16) (C := CI) (E := 133 * 10 ^ 18) TI_ok (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (S := S) (by simpa using h0) (h.trans (by norm_num))
    exact this.trans (by norm_num)
  · push Not at h
    have := fit (b := 80) (a := 48) (C := CI) (E := 702 * 10 ^ 17) TI_ok (by decide +kernel) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (S := S) (le_trans (by norm_num) h.le) (h1.trans (by norm_num))
    exact this.trans (by norm_num)

private theorem rem_le : Real.pi ^ (2 * 11 + 3) * (1 / 4) ^ (11 + 1) / ((2 * 11 + 3).factorial : ℝ) ≤ 1 / 2 ^ 66 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 11 + 3)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

private theorem cert_lo : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16 : ℝ),
    S * (1302 / 100) + 174 / 100 + 2 * |G S| + |2 + G S| + 1 / 100 + 91 / 100 ≤
      385 / 100 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL, G, Q]
  interval (precision := 40) (depth := 12)

private theorem cert_hi : ∀ S ∈ Set.Icc (1 / 16 : ℝ) (1 / 4 : ℝ),
    S * (1302 / 100) + 174 / 100 + 2 * |G S| + |2 + G S| + 1 / 100 + 48 / 100 ≤
      385 / 100 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [Mathri.Real.sinL, G, Q]
  interval (precision := 40) (depth := 12)

theorem G_le {S : ℝ} (h0 : 0 ≤ S) (h4 : S ≤ 1 / 4) : |G S| ≤ 3 := by
  unfold G
  exact bnd (a := 1 / 4) (by rw [abs_of_nonneg h0]; exact h4) (Q_le h0 h4)
    (c := 1142 / 1000) (by norm_num [abs_le]) (by norm_num)

theorem cert (S : ℝ) (hS : S ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    W S + (|2 + G S - tay 1 1 12 S| +
        Real.pi ^ (2 * 11 + 3) * (1 / 4) ^ (11 + 1) / ((2 * 11 + 3).factorial : ℝ)) ≤
      ε * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  have ha := approx hS.1 hS.2
  have hr := rem_le
  have hG := G_le hS.1 hS.2
  have hG2 : |2 + G S| ≤ 5 := (abs_add_le _ _).trans (by rw [abs_two]; linarith only [hG])
  have hW : W S ≤ (S * (1302 / 100) + 174 / 100 + 2 * |G S| + |2 + G S| + 1 / 200) / 2 ^ 53 := by
    unfold W E1
    have := hS.2
    have h0 := hS.1
    generalize |G S| = g at *
    generalize |2 + G S| = g' at *
    linarith only [hG, hG2, this, h0]
  have hc : S * (1302 / 100) + 174 / 100 + 2 * |G S| + |2 + G S| + 1 / 100 +
      (if S ≤ 1 / 16 then 91 / 100 else 48 / 100) ≤
      385 / 100 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
    split_ifs with h
    · exact cert_lo S ⟨hS.1, h⟩
    · exact cert_hi S ⟨(not_le.1 h).le, hS.2⟩
  have h2 := div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
  unfold ε
  generalize Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) = X at h2 ⊢
  generalize (if S ≤ 1 / 16 then (91 / 100 : ℝ) else 48 / 100) = q at ha h2
  linarith only [ha, hr, hW, h2]

/-- **The core**: `t·q' + b` for `q'` a signed `q1` and `b` the signed `2t`. -/
theorem core {t q' b : Binary64} {σ : ℝ} (ft : Fin64 t) (h2 : |val t| ≤ 1 / 2)
    (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |val t|) (fq : Fin64 q') (hσ : |σ| = 1)
    (hq : val q' = σ * val (q1F nf t)) (fb : Fin64 b) (hb : val b = σ * (2 * val t)) :
    Fin64 (fmaN nf t q' b) ∧ |val (fmaN nf t q' b) - σ * Real.sin (Real.pi * val t)| ≤
      ε * |Real.sin (Real.pi * val t)| := by
  obtain ⟨-, h1⟩ := q1_spec (nf := nf) ft h2
  set T := val t with hT
  have hS : T * T ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨mul_self_nonneg _, by
    have := (pm h2 h2).trans (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    rwa [abs_of_nonneg (mul_self_nonneg _)] at this⟩
  have hc := cert _ hS
  have hT0 := abs_nonneg T
  set S := T * T
  set g := val (q1F nf t)
  have hG : |G S| ≤ 4 := (G_le hS.1 hS.2).trans (by norm_num)
  have hE : E1 S ≤ 1 / 2 ^ 48 := by
    unfold E1; have := hS.2
    norm_num at hG ⊢; linarith only [hG, this]
  have hE0 : 0 ≤ E1 S := (abs_nonneg _).trans h1
  have hg : |g| ≤ |G S| + E1 S := abs_le_of_sub h1
  have hqa : |val q'| = |g| := by rw [hq, abs_mul, hσ, one_mul]
  have htq : |T * val q'| ≤ |T| * (|G S| + E1 S) := by
    rw [abs_mul, hqa]; exact mul_le_mul_of_nonneg_left hg hT0
  have htq5 : |T * val q'| ≤ 5 := by
    refine htq.trans ?_
    have := mul_le_mul h2 (show |G S| + E1 S ≤ 5 by norm_num at hE; linarith only [hG, hE])
      (by positivity) (by norm_num)
    linarith only [this]
  have hbb : |val b| ≤ 1 := by rw [hb, abs_mul, hσ, one_mul, abs_mul, abs_two]; linarith only [h2]
  obtain ⟨ff, δ, hδ, -, hv⟩ := fmaN_round nf ft fq fb (htq5.trans (by norm_num)) (hbb.trans (by norm_num))
  refine ⟨ff, ?_⟩
  rw [hv, hq, hb]
  -- the approximation
  have hap := sin_tay 11 h2
  set A := |2 + G S - tay 1 1 12 S| + Real.pi ^ (2 * 11 + 3) * (1 / 4) ^ (11 + 1) / ((2 * 11 + 3).factorial : ℝ)
    with hA
  have hap' : |T * (2 + G S) - Real.sin (Real.pi * T)| ≤ |T| * A := by
    rw [show T * (2 + G S) - Real.sin (Real.pi * T) = T * (2 + G S - tay 1 1 12 S) +
      (T * tay 1 1 (11 + 1) (T * T) - Real.sin (Real.pi * T)) by simp only [S]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [hA, mul_add, abs_mul]; exact add_le_add le_rfl hap
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * T)
  rw [abs_mul, abs_of_pos Real.pi_pos, show (Real.pi * T) ^ 2 = Real.pi ^ 2 * S by simp only [S]; ring] at hL
  -- the errors before the last rounding
  have hη : η ≤ |T| * (1 / 2 ^ 80) := by
    have : η ≤ 1 / 2 ^ 300 := Mod1D.η_tiny
    have h3 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 80)
    refine this.trans (le_trans ?_ h3); norm_num
  have hδ' : |δ| ≤ |T| * (1 / 2 ^ 53 * (|G S| + E1 S) + 1 / 2 ^ 80) := by
    rw [u_val] at hδ
    have := mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hδ, this, hη]
  set z := T * (σ * g) + δ + σ * (2 * T)
  have hz : |z - σ * (T * (2 + G S))| ≤ |T| * E1 S + |T| * (1 / 2 ^ 53 * (|G S| + E1 S) + 1 / 2 ^ 80) := by
    rw [show z - σ * (T * (2 + G S)) = σ * (T * (g - G S)) + δ by simp only [z]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hδ')
    rw [abs_mul, hσ, one_mul, abs_mul]; exact mul_le_mul_of_nonneg_left h1 hT0
  have hzb : |z| ≤ |T| * (|2 + G S| + E1 S + 1 / 2 ^ 50) := by
    have h3 := abs_le_of_sub hz
    rw [abs_mul, hσ, one_mul, abs_mul] at h3
    have h5 : 1 / 2 ^ 53 * (|G S| + E1 S) + 1 / 2 ^ 80 ≤ 1 / 2 ^ 50 := by
      norm_num at hE ⊢; linarith only [hG, hE]
    have := mul_le_mul_of_nonneg_left h5 hT0
    linarith only [h3, this]
  have hr := roundAt_err z
  rw [u_val] at hr
  have hr' : |Model.roundAt fmt z - z| ≤ |T| * (1 / 2 ^ 53 * (|2 + G S| + E1 S + 1 / 2 ^ 50) + 1 / 2 ^ 80) := by
    have := mul_le_mul_of_nonneg_left hzb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hr, this, hη]
  have h3 := abs_sub_le (Model.roundAt fmt z) z (σ * (T * (2 + G S)))
  have h4 := abs_sub_le (Model.roundAt fmt z) (σ * (T * (2 + G S))) (σ * Real.sin (Real.pi * T))
  have h5 : |σ * (T * (2 + G S)) - σ * Real.sin (Real.pi * T)| ≤ |T| * A := by
    rw [← mul_sub, abs_mul, hσ, one_mul]; exact hap'
  have h6 := mul_le_mul_of_nonneg_left hc hT0
  have h7 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ ε by unfold ε; norm_num)
  have h8 : |T| * (ε * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S))) =
      ε * (Real.pi * |T| * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by ring
  rw [h8] at h6
  refine le_trans ?_ (h6.trans h7)
  unfold W
  have h9 : |T| * (1 / 2 ^ 80 + 1 / 2 ^ 80) ≤ |T| * (1 / 2 ^ 70) :=
    mul_le_mul_of_nonneg_left (by norm_num) hT0
  linarith only [h3, h4, h5, hz, hr', h9]

private theorem two_val : Fin64 (f64w 0x4000000000000000) ∧ val (f64w 0x4000000000000000) = 2 := by
  have h := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- `2t` is a grid point. -/
private theorem grid2 {t : Binary64} (ft : Fin64 t) : OnGrid (2 * val t) := onGrid_two_mul (onGrid_val ft)

theorem kS_ok : SinKer (kS nf) ε := by
  intro t kf K ft h2 hlo hw
  have f2 : Fin64 (t + t) := add_fin ft ft (by
    rw [← two_mul, abs_mul, abs_two]; exact (by linarith only [h2] : 2 * |val t| ≤ 1).trans (by norm_num))
  have v2 : val (t + t) = 1 * (2 * val t) := by
    rw [add_exact f2 (by rw [← two_mul]; exact grid2 ft)]; ring
  obtain ⟨f1, -⟩ := q1_spec (nf := nf) ft h2
  obtain ⟨fr, hr⟩ := core (nf := nf) ft h2 hlo f1 (abs_one) (one_mul _).symm f2 v2
  rw [one_mul] at hr
  obtain ⟨fy, vy⟩ := flipD_spec fr (toNatBits_lt64 kf) hw
  refine ⟨fy, ?_⟩
  change |val (flipD _ (BitVec.ofNat 64 _ <<< 63)) - _| ≤ _
  rw [vy, ← mul_sub, abs_mul, sgn_abs, one_mul]; exact hr

theorem kC_ok : CosKer (kC nf) ε := by
  refine ⟨fun {t kf K} ft h2 hlo hw => ?_, fun t kf ft h0 => ?_⟩
  · obtain ⟨f1, -⟩ := q1_spec (nf := nf) ft h2
    obtain ⟨fq, vq⟩ := flipD_spec f1 (toNatBits_lt64 kf) hw
    obtain ⟨fc, vc⟩ := flipD_spec two_val.1 (toNatBits_lt64 kf) hw
    obtain ⟨fz, vz⟩ := zero_val
    rw [two_val.2] at vc
    set c := flipD (f64w 0x4000000000000000) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) <<< 63)
    have e : val t * val c = sgn K * (2 * val t) := by rw [vc]; ring
    have hb : |val t * val c| ≤ 1 := by
      rw [e, abs_mul, sgn_abs, one_mul, abs_mul, abs_two]; linarith only [h2]
    have hg : OnGrid (val t * val c) := by
      rw [e]; unfold sgn
      split_ifs
      · rw [neg_one_mul]; exact onGrid_neg (grid2 ft)
      · rw [one_mul]; exact grid2 ft
    have h2t : Fin64 (fmaN nf t c (f64w 0)) ∧ val (fmaN nf t c (f64w 0)) = sgn K * (2 * val t) := by
      cases nf
      · have ff : Fin64 (ExecFloat.Binary.fma t c (f64w 0)) := fma_fin ft fc fz (by
          rw [vz, add_zero]; exact hb.trans (by norm_num))
        refine ⟨ff, ?_⟩
        change val (ExecFloat.Binary.fma t c (f64w 0)) = _
        rw [fma_exact ff (by rw [vz, add_zero]; exact hg), vz, add_zero, e]
      · have fm : Fin64 (t * c) := mul_fin ft fc (hb.trans (by norm_num))
        have vm := mul_exact fm hg
        have fs : Fin64 (t * c + f64w 0) := add_fin fm fz (by
          rw [vm, vz, add_zero]; exact hb.trans (by norm_num))
        refine ⟨fs, ?_⟩
        change val (t * c + f64w 0) = _
        rw [add_exact fs (by rw [vm, vz, add_zero]; exact hg), vm, vz, add_zero, e]
    exact core (nf := nf) ft h2 hlo fq (sgn_abs K) vq h2t.1 h2t.2
  · unfold kC sgW
    rw [show bits64 kf = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) from rfl, shl63 _ (toNatBits_lt64 kf)]
    rcases zero_word ft h0 with e | e <;> rw [e] <;> split_ifs <;> cases nf <;> decide +kernel

end Mathri.Pi.F64.P2.Kernel
