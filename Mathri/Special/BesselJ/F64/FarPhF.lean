/-
The phase of the binary64 Bessel functions of large arguments as a pair: `y·(c0 + cl) + y³·Q(y²)` for `y = 2^s/a` with its
relative residual `e`. One program with FMA and one without (`phF`), their rounding errors by `Mathri.IR.SL` (`phF_spec`):
relative to `y` for `y ≥ 2^-220`, absolute below.
-/
module

public import Mathri.Special.F64.SLRun
public import Mathri.Special.BesselJ.F32.FarErr
public import Mathri.Special.F64.PairSum
import Mathri.Special.F64.PairIv
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `l`, then `f`. -/
def phOps : List SL.Op := sl% [cl, c0, e, q, u, y] {
  (h, he) := y * c0;
  w := u * q;
  g1 := y * cl;
  g := fma(h, e, g1);
  a := w + g;
  fl := he + a;
  (f, l) := h + fl; }

/-- `phOps` without FMA. -/
def phOpsN : List SL.Op := sl% [cl, c0, e, q, u, y] {
  (h, he) := dk(y, c0);
  w := u * q;
  g1 := y * cl;
  g0 := h * e;
  g := g0 + g1;
  a := w + g;
  fl := he + a;
  (f, l) := h + fl; }

/-- The phase. -/
def phF (b : Bool) (c0 cl : Binary64) (ws : List ℕ) (y e : Binary64) : Binary64 × Binary64 :=
  let t := y * y
  let r := SL.run (if b then phOps else phOpsN) [y, y * t, est .nearest b (pw3 t) 3 (fls ws), e, c0, cl]
  (r.getD 1 (SL.word 0), r.getD 0 (SL.word 0))

/-! ## The errors relative to `y` -/

/-- The upper bound of `y`: `129/256` for `jincpi`. -/
def phR (j : Bool) : ℕ := if j then 2 ^ 256 * 129 / 256 else 2 ^ 256 * 187 / 256

/-- The upper bound of `y²`. -/
def phU (j : Bool) : ℕ := if j then 2 ^ 256 * 129 * 129 / 65536 else 2 ^ 256 * 187 * 187 / 65536

def phA (j : Bool) : ℕ := if j then 2 ^ 256 / 96000 else 2 ^ 256 / 180000

def phAV (j : Bool) : List SL.AV :=
  [⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩, ⟨phU j, 0, 2 ^ 205, 1, 1074⟩, ⟨phA j, 0, if j then 3 * 2 ^ 208 / 96000 else 3 * 2 ^ 208 / 180000, 0, 1074⟩, ⟨2 ^ 205, 0, 0, 0, 1074⟩,
    ⟨2 ^ 250, 2 ^ 247, 0, 0, 120⟩, ⟨2 ^ 198, 0, 0, 0, 1074⟩]

def phOK (b j : Bool) : Bool :=
  match SL.absRun ⟨phR j, 220⟩ (if b then phOps else phOpsN) (phAV j) with
  | some (a :: c :: _) => decide (a.p = 1 ∧ a.e ≤ 11 * 2 ^ 188 ∧ a.m + a.e ≤ 2 ^ 198 ∧ c.p = 1 ∧ c.e = 0 ∧ c.m ≤ 2 ^ 251)
  | _ => false

set_option maxRecDepth 100000 in
theorem phOK_ok : ∀ b j, phOK b j = true := by decide +kernel

theorem ph_ideal (b : Bool) (xs : List Binary64) (Y U Q E C0 CL : ℝ) :
    let R := SL.irun (if b then phOps else phOpsN) xs [Y, U, Q, E, C0, CL]
    ∃ H : ℝ, R.getD 1 0 + R.getD 0 0 = Y * C0 + U * Q + H * E + Y * CL ∧ H = val (xs.getD 0 (SL.word 0) * xs.getD 4 (SL.word 0)) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, phOpsN, SL.irun, SL.Op.ideal, SL.Arg.ideal, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨_, by ring, rfl⟩
  · simp only [ite_true, phOps, SL.irun, SL.Op.ideal, SL.Arg.ideal, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨_, by ring, rfl⟩

/-! ## The absolute errors of a tiny `y` -/

/-- The operations after the product, the last sum by its parts. -/
def tiOps (b : Bool) : List SL.Op := if b then sl% [cl, c0, e, q, u, y, h, he] {
  w := u * q;
  g1 := y * cl;
  g := fma(h, e, g1);
  a := w + g;
  fl := he + a;
  f := h + fl;
  d := f - h;
  l := fl - d; } else sl% [cl, c0, e, q, u, y, h, he] {
  w := u * q;
  g1 := y * cl;
  g0 := h * e;
  g := g0 + g1;
  a := w + g;
  fl := he + a;
  f := h + fl;
  d := f - h;
  l := fl - d; }

def tiAV : List SL.AV :=
  [⟨2 ^ 40, 0, 1, 0, 1074⟩, ⟨2 ^ 40, 0, 0, 0, 1074⟩, ⟨2 ^ 40, 0, 0, 0, 1074⟩, ⟨2 ^ 40, 0, 0, 0, 1074⟩, ⟨2 ^ 256, 0, 0, 0, 1074⟩, ⟨2 ^ 205, 0, 0, 0, 1074⟩,
    ⟨2 ^ 250, 0, 0, 0, 1074⟩, ⟨2 ^ 198, 0, 0, 0, 1074⟩]

def tiOK (b : Bool) : Bool :=
  match SL.absRun oneCfg (tiOps b) tiAV with
  | some (a :: _ :: c :: _) => decide (a.p = 0 ∧ c.p = 0 ∧ a.m + a.e ≤ 2 ^ 50 ∧ c.m + c.e ≤ 2 ^ 50)
  | _ => false

theorem tiOK_ok : ∀ b, tiOK b = true := by decide +kernel

theorem ti_run (b : Bool) (y u q e c0 cl : Binary64) :
    let R := SL.run (if b then phOps else phOpsN) [y, u, q, e, c0, cl]
    let T := SL.run (tiOps b) [mulE b y c0 (y * c0), y * c0, y, u, q, e, c0, cl]
    R.getD 1 (SL.word 0) = T.getD 2 (SL.word 0) ∧ R.getD 0 (SL.word 0) = T.getD 0 (SL.word 0) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, phOpsN, tiOps, mulE, SL.run, SL.Op.eval, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, and_self]
  · simp only [ite_true, phOps, tiOps, mulE, SL.run, SL.Op.eval, SL.Arg.get, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, and_self]

/-! ## The phase -/

/-- What `phF` needs of its constants. -/
structure PhOK (j : Bool) (c0 cl : Binary64) (ws : List ℕ) : Prop where
  f0 : Fin64 c0
  fl : Fin64 cl
  h0 : 1 / 512 ≤ |val c0|
  h1 : |val c0| ≤ 1 / 64
  g : ∃ k : ℤ, val c0 * 2 ^ 120 = k
  l : |val cl| ≤ 1 / 2 ^ 58
  n : ws.length ≤ 8
  fw : ∀ c ∈ fls ws, Fin64 c
  A : absF (fls ws) ≤ if j then 1 / 96400 else 1 / 180400

/-- The conclusions of `phF_spec` for a pair `f`, `l`, from the ideals. -/
private theorem ph_fin {f l I0 I1 Y C0 CL E H Q B B' : ℝ} (y0 : 0 < Y) (h1 : |C0| ≤ 1 / 64) (he : |E| ≤ 1 / 2 ^ 51)
    (hH : |H - Y * C0| ≤ 1 / 2 ^ 53 * |Y * C0| + η) (hI : I1 + I0 = Y * C0 + Q + H * E + Y * CL) (h : |f + l - (I1 + I0)| ≤ B)
    (hB : B + 1 / 2 ^ 109 * Y + 1 / 2 ^ 1000 ≤ B') : |f + l - (Y * (C0 + C0 * E + CL) + Q)| ≤ B' := by
  have hη : η ≤ 1 / 2 ^ 1000 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have a : |Y * C0| ≤ Y * (1 / 64) := by rw [abs_mul, abs_of_pos y0]; exact mul_le_mul_of_nonneg_left h1 y0.le
  have b : |(H - Y * C0) * E| ≤ (1 / 2 ^ 53 * (Y * (1 / 64)) + 1 / 2 ^ 1000) * (1 / 2 ^ 51) := by
    rw [abs_mul]; exact mul_le_mul (hH.trans (by linarith only [a, hη])) he (abs_nonneg _) (by positivity)
  have t := abs_add_le (f + l - (I1 + I0)) ((H - Y * C0) * E)
  rw [hI, show f + l - (Y * C0 + Q + H * E + Y * CL) + (H - Y * C0) * E = f + l - (Y * (C0 + C0 * E + CL) + Q) by ring] at t
  rw [hI] at h
  have z : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  linarith only [t, h, b, hB, y0, z]

private theorem unit_mul {a c : ℝ} {m : ℕ} (h : |a| ≤ c) (hm : c * 2 ^ 256 ≤ m) : |a| * 2 ^ 256 ≤ m :=
  (mul_le_mul_of_nonneg_right h (by positivity)).trans hm

/-- `y³` as `y·(y·y)`. -/
private theorem cube {y : Binary64} (fy : Fin64 y) (h0 : 0 ≤ val y) (h1 : val y ≤ 3 / 4) :
    Fin64 (y * y) ∧ |val (y * y)| ≤ 1 ∧ |val (y * y) - val y * val y| ≤ 1 / 2 ^ 52 ∧ Fin64 (y * (y * y)) ∧
      |val (y * (y * y)) - val y * (val y * val y)| ≤ 1 / 2 ^ 52 * val y + 1 / 2 ^ 1074 := by
  have q : val y * val y ≤ 9 / 16 := (mul_le_mul h1 h1 h0 (by norm_num)).trans (by norm_num)
  have q0 := mul_self_nonneg (val y)
  have hη : η = 1 / 2 ^ 1075 := by show (2 : ℝ) ^ (-1075 : ℤ) = _; rw [zpow_neg, one_div]; norm_cast
  have hη' : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f1, v1⟩ := mul_ok fy fy (by rw [abs_of_nonneg q0]; linarith only [q])
  have e1 := round_err (val y * val y)
  rw [← v1, abs_of_nonneg q0, hη, show u = 1 / 2 ^ 53 by norm_num [u]] at e1
  have e1' : |val (y * y) - val y * val y| ≤ 1 / 2 ^ 53 * (9 / 16) + 1 / 2 ^ 1075 := e1.trans (by linarith only [q])
  have m1 : |val (y * y)| ≤ 3 / 4 := by
    have := abs_add_le (val (y * y) - val y * val y) (val y * val y)
    rw [sub_add_cancel, abs_of_nonneg q0] at this
    linarith only [this, e1', hη', q]
  have m2 : |val y * val (y * y)| ≤ val y * (3 / 4) := by rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left m1 h0
  obtain ⟨f2, v2⟩ := mul_ok fy f1 (m2.trans (by linarith only [h1]))
  have e2 := round_err (val y * val (y * y))
  rw [← v2, hη, show u = 1 / 2 ^ 53 by norm_num [u]] at e2
  refine ⟨f1, m1.trans (by norm_num), e1'.trans (by linarith only [hη']), f2, ?_⟩
  have a := abs_add_le (val (y * (y * y)) - val y * val (y * y)) (val y * (val (y * y) - val y * val y))
  rw [show val (y * (y * y)) - val y * val (y * y) + val y * (val (y * y) - val y * val y) = val (y * (y * y)) - val y * (val y * val y) by ring,
    abs_mul, abs_of_nonneg h0] at a
  have c := mul_le_mul_of_nonneg_left (e1'.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 * (19 / 32) by linarith only [hη'])) h0
  have d : (1 : ℝ) / 2 ^ 1074 = 2 * (1 / 2 ^ 1075) := by rw [show (2 : ℝ) ^ 1075 = 2 ^ 1074 * 2 by ring]; field_simp
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by positivity
  rw [d]
  linarith only [a, c, e2, m2, h0, hη0]

/-- **The phase**: `y·(c0 + c0·e + cl) + y³·Q(y²)`. -/
theorem phF_spec (b j : Bool) {c0 cl y e : Binary64} {ws : List ℕ} (P : PhOK j c0 cl ws) (fy : Fin64 y) (fe : Fin64 e) (y0 : 0 < val y)
    (y1 : val y ≤ if j then 129 / 256 else 187 / 256) (he : |val e| ≤ 1 / 2 ^ 51) :
    Fin64 (phF b c0 cl ws y e).1 ∧ Fin64 (phF b c0 cl ws y e).2 ∧ |val (phF b c0 cl ws y e).2| ≤ 1 / 2 ^ 58 * val y + 1 / 2 ^ 200 ∧
      |val (phF b c0 cl ws y e).1 + val (phF b c0 cl ws y e).2 -
        (val y * (val c0 + val c0 * val e + val cl) + val y * (val y * val y) * pvF (fls ws) (val y * val y))| ≤ 6 / 2 ^ 67 * val y + 1 / 2 ^ 200 := by
  obtain ⟨g0, gl, h0, h1, hg, hl, hn, fw, hA⟩ := P
  have y3 : val y ≤ 3 / 4 := y1.trans (by split_ifs <;> norm_num)
  obtain ⟨ft, t1, t2, fu, eu⟩ := cube fy y0.le y3
  have yy : |val y * val y| ≤ 1 := by rw [abs_mul_self]; exact (mul_le_mul y3 y3 y0.le (by norm_num)).trans (by norm_num)
  have hA' : absF (fls ws) ≤ 1 := hA.trans (by split_ifs <;> norm_num)
  obtain ⟨fq, eq⟩ := est_ok_nearest b ft t1 yy t2 (k := 3) le_rfl hn fw hA (by split_ifs <;> norm_num)
  have mq := (abs_pvF_le yy (fls ws)).trans hA
  set U := y * (y * y)
  set q := est .nearest b (pw3 (y * y)) 3 (fls ws)
  set Q := pvF (fls ws) (val y * val y)
  have yS : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 1000 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hprod : |val (y * c0) - val y * val c0| ≤ 1 / 2 ^ 53 * |val y * val c0| + η := by
    have hy1 : |val y * val c0| ≤ 2 ^ 64 := by
      rw [abs_mul, abs_of_pos y0]; exact (mul_le_mul y3 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [(mul_ok fy g0 hy1).2]
    have := round_err (val y * val c0)
    rwa [show u = 1 / 2 ^ 53 by norm_num [u]] at this
  rcases le_total (1 / 2 ^ 220) (val y) with hy | hy
  · have ok : SL.Cfg.Ok ⟨phR j, 220⟩ (val y) := by
      refine ⟨y0.le, y3.trans (by norm_num), ?_, .inr ?_⟩
      · rw [SL.S_eq]; refine (mul_le_mul_of_nonneg_right y1 (by positivity)).trans ?_; unfold phR; split_ifs <;> norm_num
      · rw [div_le_iff₀ (by positivity)] at hy; exact hy
    have G : SL.Goods (val y) (phAV j) [y, U, q, e, c0, cl] [val y, val y * (val y * val y), Q, val e, val c0, val cl] := by
      refine ⟨⟨fy, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩, ⟨fu, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩,
        ⟨fq, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩, ⟨fe, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩,
        ⟨g0, ?_, ?_, ?_, fun _ => hg⟩, ⟨gl, ?_, ?_, ?_, fun h => absurd h (lt_irrefl _)⟩, trivial⟩ <;>
        simp only [SL.S_eq, pow_zero, pow_one, mul_one, sub_self, abs_zero, zero_mul, Nat.cast_zero, abs_of_pos y0, le_refl]
      · rw [mul_comm]; exact le_of_eq (by push_cast; norm_num)
      · rw [mul_comm]; exact le_of_eq (by push_cast; norm_num)
      · rw [abs_mul, abs_of_pos y0, abs_mul_self]
        have : val y * val y * 2 ^ 256 ≤ (phU j : ℝ) := by
          refine (mul_le_mul_of_nonneg_right (mul_le_mul y1 y1 y0.le (by split_ifs <;> norm_num)) (by positivity)).trans ?_
          unfold phU; split_ifs <;> norm_num
        have := mul_le_mul_of_nonneg_left this y0.le
        linarith only [this]
      · positivity
      · push_cast; rw [one_div] at eu
        have h : |val U - val y * (val y * val y)| ≤ 1 / 2 ^ 51 * val y := by
          have : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 220) := by norm_num
          linarith only [eu, this, hy]
        have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 256)
        refine this.trans (le_of_eq ?_); ring
      · refine unit_mul mq ?_; unfold phA; cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> norm_num
      · positivity
      · refine unit_mul eq ?_; cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> norm_num
      · refine unit_mul he ?_; norm_num
      · positivity
      · refine unit_mul h1 ?_; norm_num
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right h0 (by positivity)); norm_num
      · refine unit_mul hl ?_; norm_num
      · positivity
    have O := phOK_ok b j
    unfold phOK at O
    split at O
    swap; · exact absurd O Bool.false_ne_true
    rename_i a c rs hr
    obtain ⟨p1, e1, m1, p2, e2, -⟩ := of_decide_eq_true O
    have G' := SL.absRun_good ok _ G hr
    obtain ⟨F0, H0⟩ := SL.goods_get G' (i := 0) rfl
    obtain ⟨F1, H1⟩ := SL.goods_get G' (i := 1) rfl
    obtain ⟨H, I, hH⟩ := ph_ideal b [y, U, q, e, c0, cl] (val y) (val y * (val y * val y)) Q (val e) (val c0) (val cl)
    have a1 := H0.e
    have a2 := H0.m
    have a3 := H1.e
    rw [p1, pow_one, SL.S_eq] at a1 a2
    rw [e2, Nat.cast_zero, zero_mul, SL.S_eq] at a3
    have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
    have a4 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_mul_le_mul_right (a3.trans_eq (zero_mul _).symm) S0) (abs_nonneg _)))
    refine ⟨F1, F0, ?_, ?_⟩
    · have h : |val ((SL.run (if b then phOps else phOpsN) [y, U, q, e, c0, cl]).getD 0 (SL.word 0))| * 2 ^ 256 ≤ 2 ^ 198 * val y := by
        have t := abs_add_le (val ((SL.run (if b then phOps else phOpsN) [y, U, q, e, c0, cl]).getD 0 (SL.word 0)) -
          (SL.irun (if b then phOps else phOpsN) [y, U, q, e, c0, cl] [val y, val y * (val y * val y), Q, val e, val c0, val cl]).getD 0 0)
          ((SL.irun (if b then phOps else phOpsN) [y, U, q, e, c0, cl] [val y, val y * (val y * val y), Q, val e, val c0, val cl]).getD 0 0)
        rw [sub_add_cancel] at t
        have m1' : (a.m : ℝ) + a.e ≤ 2 ^ 198 := by exact_mod_cast m1
        have t1 := mul_le_mul_of_nonneg_right t S0.le
        have t2 := mul_le_mul_of_nonneg_right m1' y0.le
        linarith only [t1, t2, a1, a2]
      show |val ((SL.run (if b then phOps else phOpsN) [y, U, q, e, c0, cl]).getD 0 (SL.word 0))| ≤ _
      have := (le_div_iff₀ S0).2 h
      refine this.trans ?_
      rw [show (2 : ℝ) ^ 198 * val y / 2 ^ 256 = 1 / 2 ^ 58 * val y by ring]
      exact le_add_of_nonneg_right (by positivity)
    · refine ph_fin y0 h1 he ?_ I (B := 11 / 2 ^ 68 * val y) ?_ (by
        have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
        refine add_le_add ?_ z
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) y0.le)
      · rw [hH]; exact hprod
      · rw [← a4]
        show |val ((SL.run (if b then phOps else phOpsN) [y, U, q, e, c0, cl]).getD 1 (SL.word 0)) + val ((SL.run (if b then phOps else phOpsN) [y, U, q, e, c0, cl]).getD 0 (SL.word 0)) - _| ≤ _
        rw [add_sub_add_left_eq_sub]
        have e1' : (a.e : ℝ) ≤ 11 * 2 ^ 188 := by exact_mod_cast e1
        have := (le_div_iff₀ S0).2 (a1.trans (mul_le_mul_of_nonneg_right e1' y0.le))
        exact this.trans (le_of_eq (by ring))
  · have hc : |val c0| ≤ 2 ^ 64 := h1.trans (by norm_num)
    have hyc : |val y * val c0| ≤ 1 / 2 ^ 226 := by
      rw [abs_mul, abs_of_pos y0]; exact (mul_le_mul hy h1 (abs_nonneg _) (by positivity)).trans (by norm_num)
    obtain ⟨fm, em⟩ := mulE_err300 b fy g0 (by rw [abs_of_pos y0]; exact y3.trans (by norm_num)) hc (hyc.trans (by norm_num))
    have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
    have mh : |val (y * c0)| ≤ 1 / 2 ^ 224 := by
      have := abs_add_le (val (y * c0) - val y * val c0) (val y * val c0)
      rw [sub_add_cancel] at this
      have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 226 := by norm_num
      linarith only [this, hprod, hyc, hη, z]
    have G : SL.Goods 1 tiAV [mulE b y c0 (y * c0), y * c0, y, U, q, e, c0, cl]
        [val y * val c0 - val (y * c0), val (y * c0), val y, val U, val q, val e, val c0, val cl] := by
      refine ⟨good_of fm ?_ ?_ ?_ fun h => absurd h (lt_irrefl _), good_of (mul_ok fy g0 (hyc.trans (by norm_num))).1 ?_ ?_ ?_ fun h => absurd h (lt_irrefl _),
        good_of fy ?_ ?_ ?_ fun h => absurd h (lt_irrefl _), good_of fu ?_ ?_ ?_ fun h => absurd h (lt_irrefl _),
        good_of fq ?_ ?_ ?_ fun h => absurd h (lt_irrefl _), good_of fe ?_ ?_ ?_ fun h => absurd h (lt_irrefl _),
        good_of g0 ?_ ?_ ?_ fun h => absurd h (lt_irrefl _), good_of gl ?_ ?_ ?_ fun h => absurd h (lt_irrefl _), trivial⟩ <;>
        try simp only [sub_self, abs_zero, zero_mul, Nat.cast_zero, le_refl]
      · refine unit_mul ((abs_sub _ _).trans (add_le_add hyc mh)) ?_; norm_num
      · positivity
      · refine unit_mul em ?_; norm_num
      · refine unit_mul mh ?_; norm_num
      · positivity
      · refine unit_mul ((abs_of_pos y0).trans_le hy) ?_; norm_num
      · positivity
      · have h : |val U| ≤ 1 / 2 ^ 218 := by
          have := abs_add_le (val U - val y * (val y * val y)) (val y * (val y * val y))
          rw [sub_add_cancel, abs_mul (val y), abs_of_pos y0] at this
          have m := mul_le_mul hy yy (abs_nonneg _) (by positivity)
          norm_num at this m eu hy yS ⊢
          linarith only [this, m, eu, hy, yS]
        refine unit_mul h ?_; norm_num
      · positivity
      · have h : |val q| ≤ 1 := by
          have := abs_add_le (val q - Q) Q
          rw [sub_add_cancel] at this
          have e' : |val q - Q| ≤ 1 / 2 := eq.trans (by split_ifs <;> norm_num)
          have m' : |Q| ≤ 1 / 2 := mq.trans (by split_ifs <;> norm_num)
          linarith only [this, e', m']
        refine unit_mul h ?_; norm_num
      · positivity
      · refine unit_mul he ?_; norm_num
      · positivity
      · refine unit_mul h1 ?_; norm_num
      · positivity
      · refine unit_mul hl ?_; norm_num
      · positivity
    have O := tiOK_ok b
    unfold tiOK at O
    split at O
    swap; · exact absurd O Bool.false_ne_true
    rename_i a d c rs hr
    obtain ⟨p1, p2, m1, m2⟩ := of_decide_eq_true O
    have G' := SL.absRun_good oneCfg_ok _ G hr
    obtain ⟨F0, H0⟩ := SL.goods_get G' (i := 0) rfl
    obtain ⟨F2, H2⟩ := SL.goods_get G' (i := 2) rfl
    obtain ⟨r1, r2⟩ := ti_run b y U q e c0 cl
    have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
    have key : ∀ {x : Binary64} {X : ℝ} {a : SL.AV}, a.Holds 1 (val x) X → a.m + a.e ≤ 2 ^ 50 → |val x| ≤ 1 / 2 ^ 206 := by
      intro x X a h hm
      have a1 := h.e
      have a2 := h.m
      rw [one_pow, mul_one, SL.S_eq] at a1 a2
      have t := abs_add_le (val x - X) X
      rw [sub_add_cancel] at t
      have hm' : (a.m : ℝ) + a.e ≤ 2 ^ 50 := by exact_mod_cast hm
      rw [le_div_iff₀ (by positivity)]
      norm_num at a1 a2 hm' ⊢
      linarith only [a1, a2, t, hm']
    have k1 := key H0 m1
    have k2 := key H2 m2
    unfold phF
    simp only []
    refine ⟨by rw [r1]; exact F2, by rw [r2]; exact F0, ?_, ?_⟩
    · rw [r2]; refine k1.trans ?_
      have : (0 : ℝ) ≤ 1 / 2 ^ 58 * val y := by positivity
      norm_num at this ⊢; linarith only [this]
    · rw [r1, r2]
      have a := abs_mul (val y) (val c0 + val c0 * val e + val cl)
      have d := abs_mul (val y) (val y * val y * Q)
      have a' : |val c0 + val c0 * val e + val cl| ≤ 1 := by
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hl).trans ?_)
        have := mul_le_mul h1 he (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at this
        norm_num at this h1 ⊢; linarith only [this, h1]
      have b' : |val y * val y * Q| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul yy (mq.trans (by split_ifs <;> norm_num : _ ≤ (1 : ℝ))) (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [abs_of_pos y0] at a d
      have a2 := mul_le_mul hy a' (abs_nonneg _) (by positivity)
      have b2 := mul_le_mul hy b' (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      have t1 := abs_add_le (val y * (val c0 + val c0 * val e + val cl)) (val y * (val y * val y) * Q)
      rw [show val y * (val y * val y) * Q = val y * (val y * val y * Q) by ring] at t1 ⊢
      rw [a, d] at t1
      have t2 := abs_add_le (val ((SL.run (tiOps b) [mulE b y c0 (y * c0), y * c0, y, U, q, e, c0, cl]).getD 2 (SL.word 0)))
        (val ((SL.run (tiOps b) [mulE b y c0 (y * c0), y * c0, y, U, q, e, c0, cl]).getD 0 (SL.word 0)))
      have z : (1 : ℝ) / 2 ^ 206 + 1 / 2 ^ 206 + (1 / 2 ^ 220 * 1 + 1 / 2 ^ 220 * 1) ≤ 1 / 2 ^ 200 := by norm_num
      have z' : 0 ≤ 6 / 2 ^ 67 * val y := by positivity
      linarith only [k1, k2, t1, t2, a2, b2, z, z']

end Mathri.Special.BesselJ.F64
