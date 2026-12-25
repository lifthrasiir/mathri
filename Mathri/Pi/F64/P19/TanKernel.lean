/-
The kernel of the table-free binary64 `tanpi` within `2^19` ulps: on `|t| ≤ 1/4`, with `s = t·t`,

    n = t·(p0 + p1·s + p2·s^2),  d = q0 + q1·s + q2·s^2
    tan(π(t + K/2)) ≈ n/d (K even), -d/n (K odd)

within `2^-34` relative (`kT_ok`), with FMA or without (`nf`): the distance of the rational function
to `tan(πt)`, next to which the roundings are nothing.
-/
module

public import Mathri.Pi.F64.Mod1.TanShell
public import Mathri.Real.PiSeries
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Real.CosTaylor
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pi.F64.P19.TanKernel

open Mathri.IR Mathri.F64 Mathri.Pi.Mod1D Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

def p0 : Nat := 0x400921fb54468f69
def p1 : Nat := 0xc00b9f8be3f7a7a9
def p2 : Nat := 0x3fd50ea367f3c609
def q0 : Nat := 0x3ff0000000000000
def q1 : Nat := 0xc0118e4be9078161
def q2 : Nat := 0x3ff8e52f7d065deb

variable (nf : Bool)

/-- `p0 + p1·s + p2·s^2`. -/
def pF (s : Binary64) : Binary64 := fmaN nf s (fmaN nf s (f64w p2) (f64w p1)) (f64w p0)

/-- The denominator. -/
def dF (s : Binary64) : Binary64 := fmaN nf s (fmaN nf s (f64w q2) (f64w q1)) (f64w q0)

/-- The kernel. -/
def kT (t kf : Binary64) : Binary64 := quotF (t * pF nf (t * t)) (dF nf (t * t)) kf

def kTIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "tan(pi*t) as a quotient n/d: n = t*p(s) and d polynomials in s = t^2.") <|
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "n" (.mul64 (v# 1) (fmaNIR nf (v# 0) (fmaNIR nf (v# 0) (.f64 p2) (.f64 p1)) (.f64 p0))) <|
  .let_ "d" (fmaNIR nf (v# 1) (fmaNIR nf (v# 1) (.f64 q2) (.f64 q1)) (.f64 q0)) <|
  quotIR (v# 1) (v# 0) (v# 4)

theorem kTIR_eval {Γ : List Ty} : KerIR (kTIR nf (Γ := Γ)) (kT nf) := fun t kf ρ => by
  simp only [kTIR, quotIR, Exp.evalP, Env.get, fmaNIR_eval, decide_eq_true_eq]; rfl

/-! ## Values -/

private theorem dp0 : Fin64 (f64w p0) ∧ val (f64w p0) = 7074237752184681 / 2 ^ 51 := by
  have h := of_decodes (w := p0) (q := 7074237752184681 / 2 ^ 51) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dp1 : Fin64 (f64w p1) ∧ val (f64w p1) = -7775247545116585 / 2 ^ 51 := by
  have h := of_decodes (w := p1) (q := -7775247545116585 / 2 ^ 51) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dp2 : Fin64 (f64w p2) ∧ val (f64w p2) = 5927069497411081 / 2 ^ 54 := by
  have h := of_decodes (w := p2) (q := 5927069497411081 / 2 ^ 54) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq0 : Fin64 (f64w q0) ∧ val (f64w q0) = 1 / 2 ^ 0 := by
  have h := of_decodes (w := q0) (q := 1 / 2 ^ 0) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq1 : Fin64 (f64w q1) ∧ val (f64w q1) = -4941531287355745 / 2 ^ 50 := by
  have h := of_decodes (w := q1) (q := -4941531287355745 / 2 ^ 50) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩
private theorem dq2 : Fin64 (f64w q2) ∧ val (f64w q2) = 7007391564848619 / 2 ^ 52 := by
  have h := of_decodes (w := q2) (q := 7007391564848619 / 2 ^ 52) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- The exact `p0 + p1·S + p2·S²`. -/
noncomputable def PP (S : ℝ) : ℝ := S * (S * (5927069497411081 / 2 ^ 54) + (-7775247545116585 / 2 ^ 51)) + (7074237752184681 / 2 ^ 51)

/-- The exact denominator. -/
noncomputable def DQ (S : ℝ) : ℝ := S * (S * (7007391564848619 / 2 ^ 52) + (-4941531287355745 / 2 ^ 50)) + (1 / 2 ^ 0)

/-! ## Errors -/

variable {nf : Bool}

/-- `t·t` for `|t| ≤ 1/4`. -/
private theorem sq_near4 {t : Binary64} (ft : Fin64 t) (h : |val t| ≤ 1 / 4) :
    Near (t * t) (val t * val t) (1 / 2 ^ 56) :=
  (sq_near ft (h.trans (by norm_num))).mono (by norm_num)

private theorem abs16 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S| ≤ 1 / 16 := by
  rw [abs_of_nonneg h0]; exact h1

private theorem pi_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S * (5927069497411081 / 2 ^ 54) + (-7775247545116585 / 2 ^ 51)| ≤ 4 :=
  bnd (abs16 h0 h1) (b := 1) (c := 35 / 10) (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)

theorem PP_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |PP S| ≤ 8 :=
  bnd (abs16 h0 h1) (pi_le h0 h1) (c := 4) (by norm_num [abs_le]) (by norm_num)

private theorem qi_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |S * (7007391564848619 / 2 ^ 52) + (-4941531287355745 / 2 ^ 50)| ≤ 5 :=
  bnd (abs16 h0 h1) (b := 2) (c := 45 / 10) (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num)

theorem DQ_le {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : |DQ S| ≤ 8 :=
  bnd (abs16 h0 h1) (qi_le h0 h1) (c := 1) (by norm_num [abs_le]) (by norm_num)

theorem DQ_mem {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) : 1 / 2 ≤ DQ S ∧ DQ S ≤ 2 := by
  have h2 := abs_le.1 ((abs_mul S _).trans_le (mul_le_mul (abs16 h0 h1) (qi_le h0 h1) (abs_nonneg _) (by norm_num)))
  unfold DQ
  constructor <;> linarith only [h2.1, h2.2]

private theorem p_near {s : Binary64} {S : ℝ} (hs : Near s S (1 / 2 ^ 56)) (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) :
    Near (pF nf s) (PP S) (1 / 2 ^ 49) := by
  have aS := abs16 h0 h1
  have n1 := Near.fmaN nf (e := 1 / 2 ^ 50) (1 / 16) 1 _ 0 3 hs (Near.of_val dp2) (Near.of_val dp1) aS
    (by norm_num [abs_le]) (pi_le h0 h1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Near.fmaN nf (1 / 16) 4 8 0 4 hs n1 (Near.of_val dp0) aS (pi_le h0 h1) (PP_le h0 h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem d_near {s : Binary64} {S : ℝ} (hs : Near s S (1 / 2 ^ 56)) (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) :
    Near (dF nf s) (DQ S) (1 / 2 ^ 49) := by
  have aS := abs16 h0 h1
  have n1 := Near.fmaN nf (e := 1 / 2 ^ 50) (1 / 16) 2 _ 0 3 hs (Near.of_val dq2) (Near.of_val dq1) aS
    (by norm_num [abs_le]) (qi_le h0 h1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Near.fmaN nf (1 / 16) 5 8 0 4 hs n1 (Near.of_val dq0) aS (qi_le h0 h1) (DQ_le h0 h1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem n_near {t : Binary64} (ft : Fin64 t) (h4 : |val t| ≤ 1 / 4) (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |val t|) :
    Fin64 (t * pF nf (t * t)) ∧ |val (t * pF nf (t * t)) - val t * PP (val t * val t)| ≤ |val t| * (1 / 2 ^ 48) := by
  set T := val t
  have hT0 := abs_nonneg T
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS1 : T * T ≤ 1 / 16 := by
    have := (pm h4 h4).trans (by norm_num : (1 / 4 : ℝ) * (1 / 4) ≤ 1 / 16)
    rwa [abs_of_nonneg hS0] at this
  have hp := p_near (nf := nf) (sq_near4 ft h4) hS0 hS1
  have hpv := hp.le (PP_le hS0 hS1)
  obtain ⟨fp, hp⟩ := hp
  set pv := val (pF nf (t * t))
  have hz : |T * pv| ≤ |T| * 9 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpv.trans (by norm_num)) hT0
  have ff : Fin64 (t * pF nf (t * t)) := mul_fin ft fp (hz.trans
    ((by linarith only [h4] : |T| * 9 ≤ 3).trans (by norm_num)))
  refine ⟨ff, ?_⟩
  have hr := roundAt_err (T * pv)
  rw [← mul_val ff, u_val] at hr
  have hη : η ≤ |T| * (1 / 2 ^ 80) := by
    have : η ≤ 1 / 2 ^ 300 := Mod1D.η_tiny
    have h3 := mul_le_mul_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 80)
    refine this.trans (le_trans ?_ h3); norm_num
  have e1 : |T * (pv - PP (T * T))| ≤ |T| * (1 / 2 ^ 49) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp hT0
  have h3 := abs_sub_le (val (t * pF nf (t * t))) (T * pv) (T * PP (T * T))
  rw [← mul_sub] at h3
  linarith only [h3, hr, hz, hη, e1, hT0]

/-! ## Against `tan(πt)` -/

open Mathri.Real.PiSeries Mathri.Poly

/-- `p0, p1, p2` in units of `2^-120`. -/
def PI : List ℤ := [4175892906596004603749649949887823872,
    -4589696050384131324902022745444843520,
    437340536503330036085221013359427584]

/-- `q0, q1, q2` in the same units. -/
def QI : List ℤ := [1329227995784915872903807060280344576,
    -5833930431365114907629261710824570880,
    2068216941136537019028292694509092864]

/-- The magnitudes `π^(2i+1)/(2i+1)!`. -/
def TS : List ℤ := [4175892906503776358826876457663557747,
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

/-- The magnitudes `π^(2i)/(2i)!`. -/
def TC : List ℤ := [1329227995784915872903807060280344576,
    6559477238624996563222824759356317910,
    5394953785264894924609473051772020885,
    1774868654090803383921846619699656113,
    312808062138752491841481003438084858,
    34303242519787390694682334059432425,
    2564844192007039781497393920951218,
    139087898491984394422924024877532,
    5719760562894829770523526751110,
    184482921649425356559702916587,
    4791509093255241624473111560,
    102359955053358473566935939,
    1830167142916550226004351]

theorem PI_ev (S : ℝ) : ev PI S / 2 ^ 120 = PP S := by
  unfold PP; simp only [PI, ev]; push_cast; ring

theorem QI_ev (S : ℝ) : ev QI S / 2 ^ 120 = DQ S := by
  unfold DQ; simp only [QI, ev]; push_cast; ring

private theorem TS_ok : tayOK 120 1 TS = true := by decide +kernel
private theorem TC_ok : tayOK 120 0 TC = true := by decide +kernel

private theorem D_0 : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16), 731 / 1000 ≤ DQ S := by
  simp only [DQ]
  interval (precision := 40) (depth := 14)

private theorem ap_0 {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1 / 16) :
    |PP S * tay 1 0 13 S - DQ S * tay 1 1 13 S| ≤ 597 / 500 / 2 ^ 34 := by
  have hs0 : 0 ≤ S := le_trans (by norm_num) h0
  have hs1 : S ≤ 1 / 16 := h1.trans (by norm_num)
  rw [← PI_ev, ← QI_ev]
  refine (fit2 (M := 120) (P := PI) (Q := QI) (TS := TS) (TC := TC) (b := 16) (a := 16)
    (E := 122641 * 10 ^ 57) TS_ok TC_ok (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num at h0 ⊢; linarith only [h0]) (by norm_num at h1 ⊢; linarith only [h1])
    (by rw [PI_ev]; exact PP_le hs0 hs1) (by rw [QI_ev]; exact DQ_le hs0 hs1)).trans ?_
  norm_num

private theorem sinc_ge : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    28 / 10 ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 40) (depth := 14)

private theorem remS : Real.pi ^ (2 * 12 + 3) * (1 / 4) ^ (12 + 1) / ((2 * 12 + 3).factorial : ℝ) ≤ 1 / 2 ^ 70 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 12 + 3)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

private theorem remC : Real.pi ^ (2 * 12 + 2) * (1 / 4) ^ (12 + 1) / ((2 * 12 + 2).factorial : ℝ) ≤ 1 / 2 ^ 66 := by
  have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le (2 * 12 + 2)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  norm_num [Nat.factorial]

/-- `ε`. -/
noncomputable def ε : ℝ := 1 / 2 ^ 34

/-- **The kernel on a piece**: `Dl ≤ d`, and the fit within `ρ·2^-34`. -/
private theorem piece {t kf : Binary64} {K : ℤ} {Dl ρ : ℝ} (ft : Fin64 t) (h4 : |val t| ≤ 1 / 4)
    (hlo : (2 : ℝ) ^ (-150 : ℤ) ≤ |val t|) (hD : Dl ≤ DQ (val t * val t)) (hD0 : 1 / 2 ≤ Dl)
    (hap : |PP (val t * val t) * tay 1 0 13 (val t * val t) -
      DQ (val t * val t) * tay 1 1 13 (val t * val t)| ≤ ρ / 2 ^ 34) (hρ : 0 ≤ ρ)
    (ha : (ρ + 1 / 1000) * (10 / 28) ≤ 985 / 1000 * Dl)
    (hw : (ExecFloat.Binary.toNatBits kf : ℤ) % 4 = K % 4) :
    Fin64 (kT nf t kf) ∧ |val (kT nf t kf) - tanV K (Real.tan (Real.pi * val t))| ≤
      ε * |tanV K (Real.tan (Real.pi * val t))| := by
  obtain ⟨fn, hn⟩ := n_near (nf := nf) ft h4 hlo
  set T := val t with hT
  have hT0 := abs_nonneg T
  have hS0 : 0 ≤ T * T := mul_self_nonneg _
  have hS1 : T * T ≤ 1 / 16 := by
    have := (pm h4 h4).trans (by norm_num : (1 / 4 : ℝ) * (1 / 4) ≤ 1 / 16)
    rwa [abs_of_nonneg hS0] at this
  have hd := d_near (nf := nf) (sq_near4 ft h4) hS0 hS1
  obtain ⟨hDl, hDh⟩ := DQ_mem hS0 hS1
  have hPP := PP_le hS0 hS1
  have hs2 := sinc_ge _ ⟨hS0, hS1⟩
  have h12 : |T| ≤ 1 / 2 := h4.trans (by norm_num)
  have hsT := sin_tay 12 h12
  have hcT := cos_tay 12 h12
  have hL := Mathri.Real.abs_sin_ge' (Real.pi * T)
  rw [abs_mul, abs_of_pos Real.pi_pos, show (Real.pi * T) ^ 2 = Real.pi ^ 2 * (T * T) by ring] at hL
  have hpi := Real.pi_pos
  have hXh : 1 / 2 ≤ Real.cos (Real.pi * T) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos hpi, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [hpi])
      (by have := mul_le_mul_of_nonneg_left h4 hpi.le; linarith only [this, hpi])
  have hX1 := Real.cos_le_one (Real.pi * T)
  have hY1 := Real.abs_sin_le_one (Real.pi * T)
  rw [Real.tan_eq_sin_div_cos]
  set S := T * T
  set X := Real.cos (Real.pi * T)
  set Y := Real.sin (Real.pi * T)
  have hX0 : 0 < X := by linarith only [hXh]
  have hY28 : 28 / 10 * |T| ≤ |Y| := by
    have := mul_le_mul_of_nonneg_left hs2 hT0; linarith only [this, hL]
  have h3 : X * |T| ≤ 1 * |Y| := by
    have := mul_le_mul_of_nonneg_right hX1 hT0; linarith only [this, hY28, hT0]
  have h2 : |T * PP S * X - DQ S * Y| ≤ |T| * ((ρ + 1 / 1000) / 2 ^ 34) := by
    have k1 : |PP S * (X - tay 1 0 13 S)| ≤ 8 * (1 / 2 ^ 66) := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul hPP (hcT.trans remC) (abs_nonneg _) (by norm_num)
    have k2 : |DQ S * (T * tay 1 1 13 S - Y)| ≤ 2 * (|T| * (1 / 2 ^ 70)) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hDl])]
      exact mul_le_mul hDh (hsT.trans (mul_le_mul_of_nonneg_left remS hT0)) (abs_nonneg _) (by norm_num)
    rw [show T * PP S * X - DQ S * Y = T * (PP S * (X - tay 1 0 13 S) +
      (PP S * tay 1 0 13 S - DQ S * tay 1 1 13 S)) + DQ S * (T * tay 1 1 13 S - Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have k3 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 hap)) hT0
    linarith only [k2, k3, hT0]
  have hnum := num_ok (a := 986 / 1000 / 2 ^ 34) hX0 hn h2 h3 hY28 (by linarith only [hD0]) hD
    (by positivity) (by positivity) (by positivity) (by
      have := div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 2 ^ 34)
      linarith only [this, hD0])
  have hDa : |DQ S| = DQ S := abs_of_nonneg (by linarith only [hDl])
  have hden : |val (dF nf (t * t)) - DQ S| ≤ 1 / 2 ^ 48 * |DQ S| := by
    rw [hDa]; refine hd.2.trans ?_; linarith only [hDl]
  refine quot_ok (V := Y / X) (D := DQ S) fn hd.1 hw ?_ ?_
    (by rw [hDa]; exact hDl) (by rw [hDa]; exact hDh) hnum hden (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by unfold ε; norm_num)
  · rw [abs_div, abs_of_pos hX0, le_div_iff₀ hX0]
    have k1 := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 2 ^ (-160 : ℤ))
    have k2 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ (-150 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [k1, k2, hlo, hY28, hT0]
  · rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; linarith only [hY1, hXh]

theorem kT_ok : TanKer (kT nf) ε := by
  intro t kf K ft h2 hlo hw
  have hS : val t * val t ≤ 1 / 16 := by
    have := (pm h2 h2).trans (by norm_num : (1 / 4 : ℝ) * (1 / 4) ≤ 1 / 16)
    rwa [abs_of_nonneg (mul_self_nonneg _)] at this
  exact piece (Dl := 731 / 1000) (ρ := 597 / 500) ft h2 hlo (D_0 _ ⟨mul_self_nonneg _, hS⟩) (by norm_num) (ap_0 (mul_self_nonneg _) hS) (by norm_num) (by norm_num) hw

end Mathri.Pi.F64.P19.TanKernel
