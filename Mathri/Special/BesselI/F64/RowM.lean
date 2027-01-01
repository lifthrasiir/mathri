/-
The rows of the binary64 modified Bessel functions in any rounding mode, with FMA: `dirPM` is `dirP` with every operation in
the mode `m`. The rows' own certificates (`RowsOK`) bound the polynomial against the function; `rowsMOK` checks the rounding errors of
the mode, from the words of a table alone, relatively to a lower bound of the polynomial. `rowsYM` and `rowsXM` are `rowsY` and
`rowsX` in any mode.
-/
module

public import Mathri.Special.BesselI.F64.Rows
public import Mathri.IR.SL.Mode
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.BesselI.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.F64.TayRow Mathri.Real Mathri.Poly Mathri.Atan
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf hiding RowC

set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- `rowKer` in the mode `m`. -/
def rowKerM (m : Mode) (ws : List ℕ) (z : Binary64) : Binary64 × Binary64 :=
  ((SL.runM m rowOps (rowIn ws z z)).getD 5 (SL.word 0), (SL.runM m rowOps (rowIn ws z z)).getD 0 (SL.word 0))

/-- `dirP` in the mode `m`, with FMA. -/
def dirPM (m : Mode) (T : List (BitVec 64)) (r : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  rowKerM m (rowW T r r) (ExecFloat.Binary.sub x (SL.word (rwAt T r 12)) m)

private theorem row_irunM (m : Mode) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z : Binary64) (Z : ℝ) :
    (SL.irunM m rowOps (rowIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z z)
      (Z :: Z :: [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
      Z * Z * (Z * Z * (Z * Z) * (Z * Z * (Z * wv w9 + wv w8) + (Z * wv w7 + wv w6)) +
        (Z * Z * (Z * wv w5 + wv w4) + (Z * wv w3 + wv w2))) +
      (wv w10 + val (ExecFloat.Binary.mul z (SL.word w0) m) - val (ExecFloat.Binary.add (SL.word w10) (ExecFloat.Binary.mul z (SL.word w0) m) m) +
        (Z * wv w0 - val (ExecFloat.Binary.mul z (SL.word w0) m) + (Z * wv w1 + wv w11))) := rfl

private theorem row_sM (m : Mode) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z : Binary64) :
    (rowKerM m [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z).1 =
      ExecFloat.Binary.add (SL.word w10) (ExecFloat.Binary.mul z (SL.word w0) m) m := rfl

private theorem row_idealM (m : Mode) {ws : List Nat} (hl : ws.length = 12) (z : Binary64) :
    val (rowKerM m ws z).1 +
      (SL.irunM m rowOps (rowIn ws z z) (val z :: val z :: ws.reverse.map wv)).getD 0 0 =
      wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    rw [row_sM]
    refine (congrArg _ (row_irunM m w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 z (val z))).trans ?_
    simp only [rowP, List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem goods_get {ρ : ℝ} : ∀ {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ},
    SL.Goods ρ as xs Xs → ∀ {i : Nat} {a : SL.AV}, as[i]? = some a →
      a.Good ρ (xs.getD i (SL.word 0)) (Xs.getD i 0)
  | _ :: _, _ :: _, _ :: _, h, 0, _, hi => by
    obtain rfl := Option.some.inj hi; exact h.1
  | _ :: _, _ :: _, _ :: _, h, i + 1, _, hi => goods_get (i := i) h.2 hi

private theorem goods_cst {ρ : ℝ} : ∀ {ws : List Nat} {as : List SL.AV}, ws.mapM SL.cst = some as →
    SL.Goods ρ as (ws.map SL.word) (ws.map wv)
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws, as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_cst has⟩

/-- The values `5` and `0` after the operations. -/
def kerOfM (m : Mode) (ops : List SL.Op) (xs : List Binary64) : Binary64 × Binary64 :=
  ((SL.runM m ops xs).getD 5 (SL.word 0), (SL.runM m ops xs).getD 0 (SL.word 0))

/-- `rowKerOKM` for any operations. -/
def kerOKM (ops : List SL.Op) (za : SL.AV) (ws : List Nat) (Er Lm : Nat) : Bool :=
  match ws.reverse.mapM SL.cst with
  | none => false
  | some as => match SL.absRunM rowCfg ops (za :: za :: as) with
    | some (l :: _ :: _ :: _ :: _ :: _ :: _) => decide (l.p = 0 ∧ l.e ≤ Er ∧ l.m + l.e ≤ Lm)
    | _ => false

/-- The bounds of the rounding errors in any mode, as `Mathri.Erf.rowKerOK`. -/
def rowKerOKM (za : SL.AV) (ws : List Nat) (Er Lm : Nat) : Bool := kerOKM rowOps za ws Er Lm

private theorem kerOfM_close (m : Mode) {ops : List SL.Op} {za : SL.AV} {ws : List Nat} {Er Lm : Nat}
    (hk : kerOKM ops za ws Er Lm = true) {z : Binary64} (hz : za.Good 1 z (val z)) {T : ℝ}
    (hid : val (kerOfM m ops (rowIn ws z z)).1 +
      (SL.irunM m ops (rowIn ws z z) (val z :: val z :: ws.reverse.map wv)).getD 0 0 = T) :
    Fin64 (kerOfM m ops (rowIn ws z z)).1 ∧ Fin64 (kerOfM m ops (rowIn ws z z)).2 ∧
      |val (kerOfM m ops (rowIn ws z z)).1 + val (kerOfM m ops (rowIn ws z z)).2 - T| ≤ Er / 2 ^ 256 ∧
      |val (kerOfM m ops (rowIn ws z z)).2| ≤ Lm / 2 ^ 256 := by
  unfold kerOKM at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i l a1 a2 a3 a4 a5 rest hrs
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hp, he, hm⟩ := hk
  have hG := SL.absRunM_good m rowCfg_ok ops (as := za :: za :: as) (xs := rowIn ws z z)
    (Xs := val z :: val z :: ws.reverse.map wv) ⟨hz, hz, goods_cst has⟩ hrs
  have g0 := goods_get hG (i := 0) rfl
  have g5 := goods_get hG (i := 5) rfl
  have hS : SL.S = 2 ^ 256 := SL.S_eq
  refine ⟨g5.1, g0.1, ?_, ?_⟩
  · rw [← hid, le_div_iff₀ (by positivity), ← hS, add_sub_add_left_eq_sub]
    have := g0.2.e
    rw [hp, pow_zero, mul_one] at this
    exact this.trans (by exact_mod_cast he)
  · rw [le_div_iff₀ (by positivity), ← hS]
    have := g0.2.val_le
    rw [hp, pow_zero, mul_one] at this
    exact this.trans (by exact_mod_cast hm)

/-- **The kernel in any mode** against its polynomial. -/
theorem kerM_close (m : Mode) {za : SL.AV} {ws : List Nat} {Er Lm : Nat} (hl : ws.length = 12)
    (hk : rowKerOKM za ws Er Lm = true) {z : Binary64} (hz : za.Good 1 z (val z)) :
    Fin64 (rowKerM m ws z).1 ∧ Fin64 (rowKerM m ws z).2 ∧
      |val (rowKerM m ws z).1 + val (rowKerM m ws z).2 - (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z))| ≤
        Er / 2 ^ 256 ∧ |val (rowKerM m ws z).2| ≤ Lm / 2 ^ 256 :=
  kerOfM_close m hk hz (row_idealM m hl z)

/-! ## The check of a row -/

/-- `⌈q·2^60⌉`, for `q ≥ 0`. -/
def up60 (q : ℚ) : ℕ := (q.num.toNat * 2 ^ 60) / q.den + 1

/-- The check of the row `ws` with the center `wc` for `x + δ` between the values of `w0` and `w1`: with `|x - c| ≤ b/2^60`, the
rounding errors are below `16/2^62` of `G`, below the polynomial, and the low part below `2^-9` of it. -/
def rowMOK (ws : List ℕ) (wc w0 w1 δ : ℕ) : Bool :=
  let r : ℚ := max (dq w1 - δ - dq wc) (dq wc + δ - dq w0) + 1 / 2 ^ 40
  let b : ℕ := up60 r
  let G : ℚ := |dq (ws.getD 10 0) + dq (ws.getD 11 0)| - pabs (rowPoly ws) ((b : ℚ) / 2 ^ 60)
  let g : ℕ := (G * 2 ^ 256).num.toNat / (G * 2 ^ 256).den
  decide (r ≤ (b : ℚ) / 2 ^ 60) && decide (b ≤ 2 ^ 60) && decide ((g : ℚ) / 2 ^ 256 ≤ G) && rowKerOKM (zAV 60 b 112) ws (g / 2 ^ 58) (g / 2 ^ 9)

/-- Every row of the table. -/
def rowsMOK (T : List (BitVec 64)) (base sh δ N : ℕ) : Bool :=
  (List.range N).all fun j => rowMOK (rowW T (rowS j) (rowS j)) (rwAt T (rowS j) 12) ((base + j) * 2 ^ sh) ((base + j + 1) * 2 ^ sh) δ

/-! ## A row in any mode -/

private theorem lip_abs {F : ℝ → ℝ} (h : Lip F) {x y : ℝ} (hd : |x - y| ≤ 5 / 2 ^ 59) (h0 : 0 < F x) :
    |F y - F x| ≤ 3 / 2 ^ 57 * F x := by
  have d0 := abs_nonneg (x - y)
  have a := h x y
  have b := h y x
  rw [abs_sub_comm y x] at b
  have e1 : Real.exp (2 * |x - y|) ≤ 1 + 11 / 2 ^ 59 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 2 * |x - y|) (by rw [abs_of_nonneg (by positivity)]; linarith only [hd, d0,
      (by norm_num : (5 : ℝ) / 2 ^ 59 ≤ 1 / 2)])
    have k := (abs_le.1 this).2
    have s : (2 * |x - y|) ^ 2 ≤ 10 / 2 ^ 59 * (10 / 2 ^ 59) := by
      rw [sq]; exact mul_le_mul (by linarith only [hd]) (by linarith only [hd]) (by positivity) (by positivity)
    have q : (10 : ℝ) / 2 ^ 59 * (10 / 2 ^ 59) ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [k, s, q, hd]
  have y0 : 0 < F y := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (2 * |x - y|)).le (not_lt.1 hc); linarith only [this, b, h0]
  have b2 := mul_le_mul_of_nonneg_right e1 y0.le
  have a2 := mul_le_mul_of_nonneg_right e1 h0.le
  have c : (3 : ℝ) / 2 ^ 57 = 12 / 2 ^ 59 := by norm_num
  rw [c, abs_le]
  constructor
  · by_contra hc
    have hc := not_le.1 hc
    have : F y ≤ F x := by linarith only [hc, mul_nonneg (by positivity : (0 : ℝ) ≤ 12 / 2 ^ 59) h0.le]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 11 / 2 ^ 59)
    linarith only [b, b2, hc, this, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 59) h0.le]
  · linarith only [a, a2, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 59) h0.le]

/-- `z = x - c` in the mode: `c + z` is `x` or near it. -/
private theorem z_okM (m : Mode) {x c : Binary64} (fx : Fin64 x) (fc : Fin64 c) (c0 : 0 < val c) (x0 : 0 ≤ val x)
    (h1 : val x ≤ 2 * val c) (h2 : val x ≤ 2 ^ 8)
    (hr : val c ≤ 2 * val x ∧ 1 / 2 ^ 50 ≤ val x ∨ val x < val c / 2 ∧ val c ≤ 1 / 32 ∧ 1 / 2 ^ 40 ≤ val c)
    {a t : ℕ} (hc : val c = (a : ℝ) / 2 ^ t) (ht : t ≤ 100) :
    Fin64 (ExecFloat.Binary.sub x c m) ∧ |val x - (val c + val (ExecFloat.Binary.sub x c m))| ≤ 5 / 2 ^ 59 ∧
      (val c ≤ 2 * val x → val c + val (ExecFloat.Binary.sub x c m) = val x) ∧
      ∃ k : ℤ, val (ExecFloat.Binary.sub x c m) * 2 ^ 112 = k := by
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have big8 : (2 : ℝ) ^ 9 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 9 = 2 ^ (9 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rcases hr with ⟨h, h5⟩ | ⟨h, h32, h40⟩
  · obtain ⟨fz', vz'⟩ := sub_sterb fx fc h1 h (h2.trans (by norm_num))
    obtain ⟨fz, vz⟩ := subM_exact m fx fc (by
      rw [abs_le]; norm_num at h2 big8 ⊢; constructor <;> linarith only [h1, h, h2, x0, c0, big8]) (vz' ▸ onGrid_val fz')
    refine ⟨fz, by rw [vz, add_sub_cancel, sub_self, abs_zero]; positivity, fun _ => by rw [vz]; ring, ?_⟩
    obtain ⟨k, hm⟩ := exists_int_of_le (onGrid_val fx) (-50) (by
      rw [abs_of_nonneg x0]; refine le_trans (le_of_eq ?_) h5; norm_num)
    refine ⟨k * 2 ^ 10 - a * 2 ^ (112 - t), ?_⟩
    have e : (2 : ℝ) ^ 112 = 2 ^ (112 - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [vz, hc, sub_mul, hm]
    push_cast
    congr 1
    · norm_num; ring
    · rw [e]; field_simp
  · have hv : |val x - val c| ≤ 1 / 32 := by rw [abs_le]; constructor <;> linarith only [x0, h, h32, c0]
    obtain ⟨fz, er⟩ := subM_err m fx fc (hv.trans (by linarith only [big]))
    have er' : |val (ExecFloat.Binary.sub x c m) - (val x - val c)| ≤ 5 / 2 ^ 59 := by
      have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
      have hη : 2 * η ≤ 1 / 2 ^ 59 := by norm_num [η]
      rw [hu] at er
      have := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have e : (1 : ℝ) / 2 ^ 52 * (1 / 32) = 4 / 2 ^ 59 := by norm_num
      linarith only [er, this, hη, e]
    have er2 : |val x - (val c + val (ExecFloat.Binary.sub x c m))| ≤ 5 / 2 ^ 59 := by
      rw [← abs_neg, show -(val x - (val c + val (ExecFloat.Binary.sub x c m))) = val (ExecFloat.Binary.sub x c m) - (val x - val c) by ring]
      exact er'
    refine ⟨fz, er2, fun h' => by linarith only [h, h', c0], ?_⟩
    obtain ⟨k, hm⟩ := exists_int_of_le (onGrid_val fz) (-50) (by
      have a1 := (abs_le.1 er').2
      have a2 : -(val (ExecFloat.Binary.sub x c m)) ≤ |val (ExecFloat.Binary.sub x c m)| := neg_le_abs _
      have a3 : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 / 2 ^ 40 / 2 - 5 / 2 ^ 59 := by norm_num
      exact a3.trans (by linarith only [a1, a2, h, h40]))
    exact ⟨k * 2 ^ 10, by rw [hm]; push_cast; norm_num; ring⟩

/-- What `rowMOK` and the polynomial's own bounds give for `z`. -/
theorem rowMOK_spec (m : Mode) {ws : List ℕ} {wc w0 w1 δ : ℕ} (h : rowMOK ws wc w0 w1 δ = true) (hl : ws.length = 12)
    (hfin : rowFin ws = true) (f0 : isFinW (ws.getD 10 0) = true) (f1 : isFinW (ws.getD 11 0) = true) {z : Binary64} (fz : Fin64 z)
    (hg : ∃ k : ℤ, val z * 2 ^ 112 = k) (h1 : val z ≤ dq w1 - δ - dq wc + 1 / 2 ^ 40) (h2 : -(dq wc + δ - dq w0 + 1 / 2 ^ 40) ≤ val z)
    {V : ℝ} (hV : 0 < V) {ε : ℝ} (ε1 : ε ≤ 1 / 2 ^ 20)
    (hP : |wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val z) - V| ≤ ε * V) :
    Fin64 (rowKerM m ws z).1 ∧ Fin64 (rowKerM m ws z).2 ∧ |val (rowKerM m ws z).1 + val (rowKerM m ws z).2 - V| ≤ (ε + 17 / 2 ^ 62) * V ∧
      |val (rowKerM m ws z).2| ≤ 65 / 64 / 2 ^ 9 * V := by
  unfold rowMOK at h
  dsimp only at h
  set r : ℚ := max (dq w1 - δ - dq wc) (dq wc + δ - dq w0) + 1 / 2 ^ 40 with hr
  set b : ℕ := up60 r
  set G : ℚ := |dq (ws.getD 10 0) + dq (ws.getD 11 0)| - pabs (rowPoly ws) ((b : ℚ) / 2 ^ 60) with hG
  set g : ℕ := (G * 2 ^ 256).num.toNat / (G * 2 ^ 256).den
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, hk⟩ := h
  have hrb := (Rat.cast_le (K := ℝ)).2 k1
  have ha := (Rat.cast_le (K := ℝ)).2 (add_le_add_left (le_max_left (dq w1 - δ - dq wc) (dq wc + δ - dq w0)) (1 / 2 ^ 40 : ℚ))
  have hb := (Rat.cast_le (K := ℝ)).2 (add_le_add_left (le_max_right (dq w1 - δ - dq wc) (dq wc + δ - dq w0)) (1 / 2 ^ 40 : ℚ))
  rw [← hr] at ha hb
  push_cast at ha hb hrb
  have hz : |val z| ≤ (b : ℝ) / 2 ^ 60 := by rw [abs_le]; constructor <;> linarith only [ha, hb, hrb, h1, h2]
  obtain ⟨g1, g2, g3, g4⟩ := kerM_close m hl hk (LogRow.zAV_good (s := 60) (by norm_num) fz hz hg)
  refine ⟨g1, g2, ?_⟩
  have eR : rowP ws (val z) (val z) = pv (rowPoly ws) (val z) := by
    have := rowP_eq hfin (z := val z) (σ := 1); rwa [one_mul, one_mul] at this
  have q2 := abs_pv_le (r := (b : ℚ) / 2 ^ 60) (s := val z) (by push_cast; exact hz) (rowPoly ws)
  have hGr : ((G : ℚ) : ℝ) = |(dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0)| - (pabs (rowPoly ws) ((b : ℚ) / 2 ^ 60) : ℚ) := by
    rw [hG]; push_cast; rfl
  have k3' := (Rat.cast_le (K := ℝ)).2 k3
  rw [hGr] at k3'
  push_cast at k3'
  rw [wv_dq f0, wv_dq f1, eR] at hP g3
  set p := pv (rowPoly ws) (val z)
  set H : ℝ := (dq (ws.getD 10 0) : ℝ) + dq (ws.getD 11 0)
  -- `g/2^256` is below `V`, up to `ε`
  have gV : (g : ℝ) / 2 ^ 256 ≤ (1 + 1 / 2 ^ 20) * V := by
    have t1 := abs_sub_abs_le_abs_sub H (-p)
    rw [abs_neg, sub_neg_eq_add] at t1
    have t2 := abs_le_of_sub hP
    rw [abs_of_pos hV] at t2
    have t3 := mul_le_mul_of_nonneg_right ε1 hV.le
    linarith only [t1, t2, t3, q2, k3']
  have n1 : ((g / 2 ^ 58 : ℕ) : ℝ) ≤ g / 2 ^ 58 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := g) (n := 2 ^ 58)
  have n2 : ((g / 2 ^ 9 : ℕ) : ℝ) ≤ g / 2 ^ 9 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := g) (n := 2 ^ 9)
  have p256 : (0 : ℝ) < 2 ^ 256 := by positivity
  constructor
  · have a := abs_sub_le (val (rowKerM m ws z).1 + val (rowKerM m ws z).2) (H + p) V
    have c := g3.trans (div_le_div_of_nonneg_right n1 p256.le)
    rw [div_right_comm] at c
    have d := div_le_div_of_nonneg_right gV (by positivity : (0 : ℝ) ≤ 2 ^ 58)
    have e : (1 + 1 / 2 ^ 20) * V / 2 ^ 58 ≤ 17 / 2 ^ 62 * V := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) hV.le
    linarith only [a, c, d, e, hP]
  · have c := g4.trans (div_le_div_of_nonneg_right n2 p256.le)
    rw [div_right_comm] at c
    have d := div_le_div_of_nonneg_right gV (by positivity : (0 : ℝ) ≤ 2 ^ 9)
    have e : (1 + 1 / 2 ^ 20) * V / 2 ^ 9 ≤ 65 / 64 / 2 ^ 9 * V := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) hV.le
    exact c.trans (d.trans e)

/-- **A row in any mode**: `s + l` against `F(x)`. -/
theorem cellM_spec (m : Mode) {F : ℝ → ℝ} {ws : List ℕ} {wc w0 w1 δ a t n : ℕ} (hL : δ ≠ 0 → Lip F) {C : RowC}
    (hF : Tay F ((a : ℝ) / 2 ^ t) C) (h : cellOK ws wc w0 w1 δ a t n C = true) (hM : rowMOK ws wc w0 w1 δ = true)
    (hpos : ∀ x, 0 ≤ x → 0 < F x) {x : Binary64} (fx : Fin64 x) (x0 : 0 ≤ val x) (h0 : (dq w0 : ℝ) ≤ val x + δ + 1 / 2 ^ 44)
    (h1 : val x + δ ≤ dq w1) {c : Binary64} (hw : c = SL.word wc) :
    Pr (rowKerM m ws (ExecFloat.Binary.sub x c m)).1 (rowKerM m ws (ExecFloat.Binary.sub x c m)).2 (F (val x)) (182 / 2 ^ 62) (1 / 2 ^ 8) := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hf⟩, hc⟩, ht⟩, g1, g2, g3, g4⟩, g5⟩, g6⟩, g7⟩, l0, l1, l2, m1⟩, n1, n2⟩ := h
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq hf)
  replace fc : Fin64 c := by rw [hw]; exact fc
  replace vc : val c = dq wc := by rw [hw]; exact vc
  have hcR : val c = (a : ℝ) / 2 ^ t := by rw [vc, hc]; push_cast; rfl
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' := (Rat.cast_le (K := ℝ)).2 g2
  have g3' := (Rat.cast_lt (K := ℝ)).2 g3
  have g6' := (Rat.cast_le (K := ℝ)).2 g6
  have g7' := (Rat.cast_le (K := ℝ)).2 g7
  push_cast at g1' g2' g3' g6' g7'
  rw [← vc] at g1' g3' g6' g7'
  have p45 : (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 40 / 4 := by norm_num
  have p40 : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hr2 : val c ≤ 2 * val x ∧ 1 / 2 ^ 50 ≤ val x ∨ val x < val c / 2 ∧ val c ≤ 1 / 32 ∧ 1 / 2 ^ 40 ≤ val c := by
    rcases g5 with g | ⟨g, g8, g9, -⟩
    · have g' := (Rat.cast_le (K := ℝ)).2 g
      push_cast at g'
      rw [← vc] at g'
      left; constructor
      · linarith only [g', h0, p45, p40]
      · have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 / 4 := by norm_num
        linarith only [g', h0, p45, g3', this]
    · have g8' := (Rat.cast_le (K := ℝ)).2 g8
      have g9' := (Rat.cast_le (K := ℝ)).2 g9
      push_cast at g8' g9'
      rw [← vc] at g8' g9'
      rcases le_or_gt (val c / 2) (val x) with q | q
      · left
        have : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 40 / 2 := by norm_num
        exact ⟨by linarith only [q], by linarith only [q, g9', this]⟩
      · exact .inr ⟨q, g8', g9'⟩
  obtain ⟨fz, ez, ex, hg⟩ := z_okM m fx fc g3' x0 (by linarith only [g1', h1]) (by linarith only [g2', h1, hδ0]) hr2 hcR ht
  set z := ExecFloat.Binary.sub x c m
  have p57 : (5 : ℝ) / 2 ^ 59 ≤ 1 / 2 ^ 40 / 4 := by norm_num
  obtain ⟨ez1, ez2⟩ := abs_le.1 ez
  have i1 : ((C.u : ℝ) - C.v) / 2 ^ C.s ≤ val z := by linarith only [g6', h0, ez2, p45, p57, p40]
  have i2 : val z ≤ ((C.u : ℝ) + C.v) / 2 ^ C.s := by linarith only [g7', h1, ez1, p57, p40]
  have lo := (TayRow.rowOK_spec true hF hr fz hg i1 i2).2.2.2
  rw [← hcR] at lo
  -- the polynomial
  simp only [TayRow.rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hp, -⟩, hE⟩, -⟩ := hr
  obtain ⟨hl, hz, hz1, k1, -⟩ := TayRow.polyOK_spec hF hp i1 i2
  simp only [TayRow.polyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨hrt, -⟩, f0⟩, f1⟩, -⟩, -⟩, -⟩ := hp
  have hfin : rowFin ws = true := by
    simp only [rowTayOK, Bool.and_eq_true] at hrt; exact hrt.1.1
  rw [← hcR] at k1
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have hP0 : (0 : ℝ) ≤ TayRow.errP C := by unfold TayRow.errP; push_cast; positivity
  have q1 := mul_le_mul_of_nonneg_right hz hP0
  have e0 : (0 : ℝ) ≤ (C.Er : ℝ) / 2 ^ 256 := by positivity
  have k2 := k1.trans (by linarith only [q1, hE', e0] : _ ≤ (C.E : ℝ) / 2 ^ 100)
  -- the value at `c + z` and at `x`
  have Fx := hpos (val x) x0
  set y := val c + val z with hy
  have hF2 : 0 < F y ∧ |F y - F (val x)| ≤ 3 / 2 ^ 57 * F (val x) ∧ (y = val x ∨ n ≤ 32) := by
    rcases hr2 with q | q
    · rw [ex q.1, sub_self, abs_zero]; exact ⟨Fx, mul_nonneg (by positivity) Fx.le, .inl rfl⟩
    · rcases g5 with g | ⟨g, -, -, g'⟩
      · exfalso
        have g' := (Rat.cast_le (K := ℝ)).2 g
        push_cast at g'
        rw [← vc] at g'
        linarith only [g', h0, p45, p40, q.1, g3']
      · have k := lip_abs (hL (by rintro rfl; rw [g] at g4; norm_num at g4)) ez Fx
        have : (3 : ℝ) / 2 ^ 57 ≤ 1 / 2 := by norm_num
        have k0 := mul_le_mul_of_nonneg_right this Fx.le
        exact ⟨by linarith only [(abs_le.1 k).1, k0, Fx], k, .inr g'⟩
  obtain ⟨Fy, e1, e2⟩ := hF2
  rw [abs_of_pos Fy] at lo
  have l1' : (C.E : ℝ) * 2 ^ 62 ≤ n * C.lo := by exact_mod_cast l1
  have m0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have b1 : (C.E : ℝ) / 2 ^ 100 ≤ n / 2 ^ 62 * F y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (l1'.trans (le_of_eq ?_)) (by positivity : (0 : ℝ) < 2 ^ 62)
    field_simp
  have n164 : (n : ℝ) ≤ 164 := by exact_mod_cast m1
  obtain ⟨r1, r2, r3, r4⟩ := rowMOK_spec m hM hl hfin f0 f1 fz hg
    (by rw [← vc]; linarith only [h1, ez1, p57, p40]) (by rw [← vc]; linarith only [h0, ez2, p45, p57, p40]) Fy
    (ε := n / 2 ^ 62) ((div_le_div_of_nonneg_right n164 (by positivity)).trans (by norm_num)) (k2.trans b1)
  have k3 := (abs_le.1 e1).2
  refine ⟨r1, r2, ?_, ?_⟩
  · rcases e2 with q | q
    · rw [q] at r3
      refine r3.trans (mul_le_mul_of_nonneg_right ?_ Fx.le)
      have := div_le_div_of_nonneg_right n164 (by positivity : (0 : ℝ) ≤ 2 ^ 62)
      norm_num at this ⊢; linarith only [this]
    · have q' : (n : ℝ) ≤ 32 := by exact_mod_cast q
      have t := abs_sub_le (val (rowKerM m ws z).1 + val (rowKerM m ws z).2) (F y) (F (val x))
      have b3 := mul_le_mul_of_nonneg_right (add_le_add_left (div_le_div_of_nonneg_right q' (by positivity : (0 : ℝ) ≤ 2 ^ 62)) (17 / 2 ^ 62)) Fy.le
      norm_num at r3 b3 e1 k3 t ⊢
      linarith only [r3, b3, e1, k3, t, Fx]
  · refine r4.trans ?_
    norm_num at k3 ⊢
    linarith only [k3, Fx]

/-! ## The rows together -/

/-- The `n` rows from `a` on: the check in parts. -/
def rowsMOKc (T : List (BitVec 64)) (base sh δ a n : ℕ) : Bool :=
  (List.range n).all fun i => rowMOK (rowW T (rowS (a + i)) (rowS (a + i))) (rwAt T (rowS (a + i)) 12) ((base + (a + i)) * 2 ^ sh)
    ((base + (a + i) + 1) * 2 ^ sh) δ

theorem rowsMOKc_add {T : List (BitVec 64)} {base sh δ a n : ℕ} (h : rowsMOK T base sh δ a = true) (h' : rowsMOKc T base sh δ a n = true) :
    rowsMOK T base sh δ (a + n) = true := by
  simp only [rowsMOK, rowsMOKc, List.all_eq_true, List.mem_range] at *
  intro j hj
  by_cases c : j < a
  · exact h j c
  · have := h' (j - a) (by omega)
    rwa [Nat.add_sub_cancel' (not_lt.1 c)] at this

theorem rowsMOK_at {T : List (BitVec 64)} {base sh δ N : ℕ} (h : rowsMOK T base sh δ N = true) {j : ℕ} (hj : j < N) :
    rowMOK (rowW T (rowS j) (rowS j)) (rwAt T (rowS j) 12) ((base + j) * 2 ^ sh) ((base + j + 1) * 2 ^ sh) δ = true := by
  simp only [rowsMOK, List.all_eq_true, List.mem_range] at h; exact h j hj

/-- `rowsX` in any mode. -/
theorem rowsXM (m : Mode) {T : List (BitVec 64)} {base sh N : ℕ} {F : ℝ → ℝ} (hb : baseOK base sh N = true)
    (h : RowsOK T base sh 0 N F) (hM : rowsMOK T base sh 0 N = true) (hpos : ∀ x, 0 ≤ x → 0 < F x) {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x)
    (h0 : (dq (base * 2 ^ sh) : ℝ) ≤ val x) (h1 : val x < dq ((base + N) * 2 ^ sh)) :
    Pr (dirPM m T (ixY sh (BitVec.ofNat 32 base) x) x).1 (dirPM m T (ixY sh (BitVec.ofNat 32 base) x) x).2 (F (val x))
      (182 / 2 ^ 62) (1 / 2 ^ 8) := by
  obtain ⟨j, hj, hi, l, r⟩ := ix_spec hb fx x0 h0 h1
  obtain ⟨a, t, n, C, hc, hF⟩ := h j hj
  rw [hi]
  exact cellM_spec m (fun h => absurd rfl h) hF hc (rowsMOK_at hM hj) hpos fx x0.le
    (by rw [Nat.cast_zero, add_zero]; linarith only [l, (by positivity : (0 : ℝ) < 1 / 2 ^ 44)])
    (by rw [Nat.cast_zero, add_zero]; exact r.le) rfl

/-- `rowsY` in any mode. -/
theorem rowsYM (m : Mode) {T : List (BitVec 64)} {base sh N δ : ℕ} {F : ℝ → ℝ} (hb : baseOK base sh N = true)
    (h : RowsOK T base sh δ N F) (hM : rowsMOK T base sh δ N = true) (hL : Lip F) (hpos : ∀ x, 0 ≤ x → 0 < F x) {x o : Binary64} (fx : Fin64 x)
    (x0 : 0 ≤ val x) (fo : Fin64 o) (vo : val o = δ) (d1 : 1 ≤ δ) (d2 : δ ≤ 4) (h0 : (dq (base * 2 ^ sh) : ℝ) ≤ δ)
    (h1 : val (ExecFloat.Binary.add o x m) < dq ((base + N) * 2 ^ sh)) (h2 : val x ≤ 32) :
    Pr (dirPM m T (ixY sh (BitVec.ofNat 32 base) (ExecFloat.Binary.add o x m)) x).1
      (dirPM m T (ixY sh (BitVec.ofNat 32 base) (ExecFloat.Binary.add o x m)) x).2 (F (val x)) (182 / 2 ^ 62) (1 / 2 ^ 8) := by
  have d1' : (1 : ℝ) ≤ δ := by exact_mod_cast d1
  have d2' : (δ : ℝ) ≤ 4 := by exact_mod_cast d2
  have hs : |val o + val x| ≤ 36 := by rw [vo, abs_of_nonneg (by linarith only [x0, d1'])]; linarith only [h2, d2']
  have hs' : |val o + val x| ≤ 2 ^ (1023 : ℤ) := hs.trans (by
    have : (2 : ℝ) ^ (6 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num)
  obtain ⟨fy, vy⟩ := addM_spec m fo fx hs'
  obtain ⟨-, er⟩ := addM_err m fo fx hs'
  set Y := ExecFloat.Binary.add o x m
  have g0 : OnGrid (δ : ℝ) := by rw [← vo]; exact onGrid_val fo
  have y1 : (δ : ℝ) ≤ val Y := by
    have := Model.roundAt_mono fmt (show (δ : ℝ) ≤ val o + val x by rw [vo]; linarith only [x0]) m
    rwa [roundAtM_of_onGrid m g0, ← vy] at this
  obtain ⟨j, hj, hi, l, r⟩ := ix_spec hb fy (by linarith only [y1, d1']) (h0.trans y1) h1
  obtain ⟨a, t, n, C, hc, hF⟩ := h j hj
  rw [hi]
  have e2 : |val Y - (val o + val x)| ≤ 1 / 2 ^ 44 := by
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
    rw [hu] at er
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    norm_num at er this hη ⊢; linarith only [er, this, hη]
  rw [vo] at e2 vy
  have hf : isFinW ((base + j + 1) * 2 ^ sh) = true := by
    simp only [baseOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hb; exact hb.2 (j + 1) (by omega)
  exact cellM_spec m (fun _ => hL) hF hc (rowsMOK_at hM hj) hpos fx x0
    (by linarith only [l, (abs_le.1 e2).2])
    (by
      by_contra hc'
      have g := Model.roundAt_mono fmt (show (dq ((base + j + 1) * 2 ^ sh) : ℝ) ≤ δ + val x by linarith only [not_le.1 hc']) m
      rw [roundAtM_of_onGrid m (by obtain ⟨f1, v1⟩ := of_decodes (decodes_dq hf); rw [← v1]; exact onGrid_val f1), ← vy] at g
      linarith only [g, r]) rfl

end Mathri.Special.BesselI.F64
