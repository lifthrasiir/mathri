/-
The kernel of the rows of the binary64 Bessel functions (`Ker.lean`) in any rounding mode, with FMA (docs/besselj.md):

    p + pe = z·c1h exactly,   s + e = h0 + p   by a fast two-sum of the larger and the smaller of them

and `l` as there. `s + l` is the function within less than `2^-54` of it, and `l` small, which the last addition of a directed
mode needs (`Mathri.F64.fixDD`). `KerG` says what a bound `E` of the rounding errors gives: `kerOKM` computes one for `|z|` below
a bound, `relOKM` one relative to `|z|`.
-/
module

public import Mathri.Special.BesselJ.F64.Row
public import Mathri.IR.SL.Mode
public import Mathri.IR.Prims
public import Mathri.F64.Mode
import Mathri.IR.SL.Exact
import Mathri.IR.SL.Sound
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.TwoProdM
import Mathri.Special.F64.EllMain
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The larger and the smaller of two numbers. -/
def srt (a b : Binary64) : Binary64 × Binary64 :=
  if Prim.fabs.sem (a, ()) < Prim.fabs.sem (b, ()) then (b, a) else (a, b)

/-- `l` from `pe` and `e`, in the mode `m`. -/
def lVM (m : Mode) (w : ℕ → Binary64) (z pe e : Binary64) : Binary64 := (SL.runM m lOps (lIn w z pe e)).getD 0 (SL.word 0)

/-- `s` and `l` in the mode `m`. -/
def kerVM (m : Mode) (w : ℕ → Binary64) (z : Binary64) : Binary64 × Binary64 :=
  let p := mul64M m z (w 2)
  let t := srt (w 0) p
  let s := add64M m t.1 t.2
  (s, lVM m w z (fma64M m z (w 2) (-p)) (sub64M m t.2 (sub64M m s t.1)))

/-! ## The two-sum -/

theorem fabs_val {x : Binary64} (fx : Fin64 x) : Fin64 (Prim.fabs.sem (x, ())) ∧ val (Prim.fabs.sem (x, ())) = |val x| := by
  obtain ⟨f, v, -⟩ := abs_ok fx
  exact ⟨f, v⟩

theorem srt_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) : Fin64 (srt a b).1 ∧ Fin64 (srt a b).2 ∧ |val (srt a b).2| ≤ |val (srt a b).1| ∧
    val (srt a b).1 + val (srt a b).2 = val a + val b := by
  obtain ⟨f1, v1⟩ := fabs_val fa
  obtain ⟨f2, v2⟩ := fabs_val fb
  unfold srt
  split_ifs with h
  · rw [lt_iff f1 f2, v1, v2] at h
    exact ⟨fb, fa, h.le, add_comm _ _⟩
  · rw [lt_iff f1 f2, v1, v2] at h
    exact ⟨fa, fb, not_lt.1 h, rfl⟩

/-- **Fast two-sum** in any mode: the error but for a rounding. -/
theorem f2sM (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : |val y| ≤ |val x|)
    (h0 : val y = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val x|) (hx : |val x| ≤ 2 ^ 64) :
    Fin64 (add64M m x y) ∧ |val (add64M m x y) - (val x + val y)| ≤ |val x + val y| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      Fin64 (sub64M m y (sub64M m (add64M m x y) x)) ∧
      |val (sub64M m y (sub64M m (add64M m x y) x)) - (val x + val y - val (add64M m x y))| ≤
        |val x + val y - val (add64M m x y)| / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have T : (2 : ℝ) ^ 64 * 8 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have t64 : (1 : ℝ) ≤ 2 ^ 64 := by norm_num
  have er : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 1 / 2 ^ 1000 := fun v => by
    have h1 := roundAtM_err m v
    rw [u_val] at h1
    have h2 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    have h3 : 2 * (1 / 2 ^ 53) * |v| = |v| / 2 ^ 52 := by ring
    linarith only [h1, h2, h3]
  generalize (2 : ℝ) ^ 64 = A at *
  have t0 := abs_add_le (val x) (val y)
  obtain ⟨fs, vs⟩ := addM_spec m fx fy (by linarith only [t0, h, hx, T, t64])
  have es := er (val x + val y)
  rw [← vs] at es
  have d2 : |val x + val y| / 2 ^ 52 ≤ |val x + val y| := div_le_self (abs_nonneg _) (by norm_num)
  have e1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have g1 : OnGrid (val (add64M m x y) - val x) := by
    rcases h0 with h0 | h0
    · rw [vs, h0, add_zero, roundAtM_of_onGrid m (onGrid_val fx), sub_self]; exact onGrid_zero
    · have := onGrid_neg (f2s_first_onGrid m (onGrid_val fx) (onGrid_val fy) h h0)
      rw [neg_sub] at this; rw [vs]; exact this
  have a1 := abs_le.1 es
  have a3 := abs_le.1 (h.trans hx)
  have a4 := abs_le.1 hx
  obtain ⟨f1, v1⟩ := subM_exact m fs fx (by
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a3.1, a3.2, T, t64, d2, e1, t0, h, hx]) g1
  obtain ⟨f2, v2⟩ := subM_spec m fy f1 (by
    rw [v1, abs_le]; constructor <;> linarith only [a1.1, a1.2, T, t64, d2, e1, t0, h, hx])
  refine ⟨fs, es, f2, ?_⟩
  have := er (val y - val (sub64M m (add64M m x y) x))
  rw [← v2, v1, show val y - (val (add64M m x y) - val x) = val x + val y - val (add64M m x y) by ring] at this
  exact this

/-! ## The rounding errors -/

private theorem l_irunM (m : Mode) (xs : List Binary64) (E P Z k14 k13 k12 k11 k10 k9 k8 k7 k6 k5 k4 k3 k1 : ℝ) :
    (SL.irunM m lOps xs [E, P, Z, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k1]).getD 0 0 =
      Z * Z * (Z * Z * (Z * Z) * (Z * Z * (Z * Z) * (Z * Z * k14 + (Z * k13 + k12)) + (Z * Z * (Z * k11 + k10) + (Z * k9 + k8))) +
        (Z * Z * (Z * k7 + k6) + (Z * k5 + k4))) + (E + (P + (Z * k3 + k1))) := rfl

private theorem l_idealM (m : Mode) (ws : List ℕ) (xs : List Binary64) (z P E : ℝ) :
    (SL.irunM m lOps xs (lId ws z P E)).getD 0 0 = rowT ws z - wv (ws.getD 0 0) - z * wv (ws.getD 2 0) + (E + P) := by
  unfold lId
  rw [l_irunM, rowT, rowQ]; ring

/-- The bounds of `h0 + p`'s error and of `pe` in `l`, as `eAV`. -/
def eAVM (p H P : ℕ) : List SL.AV :=
  [⟨(H + 2 * P) / 2 ^ 52 + 2, 0, ((H + 2 * P) / 2 ^ 52 + 2) / 2 ^ 52 + 2, p, 1074⟩, ⟨P / 2 ^ 52 + 2, 0, 0, p, 1074⟩]

/-- What the rounding errors of a row leave, `E` for `E·2^-256·ρ`: an error of `E`, and `l` of less than `2^51` times that. -/
def KerG (m : Mode) (ws : List ℕ) (z : Binary64) (E : ℝ) : Prop :=
  Fin64 (kerVM m (wf ws) z).1 ∧ Fin64 (kerVM m (wf ws) z).2 ∧
    |val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - rowT ws (val z)| ≤ E ∧ |val (kerVM m (wf ws) z).2| ≤ 2 ^ 51 * E

private theorem goods_cstM (ρ : ℝ) (ws : List ℕ) : ∀ {is : List ℕ} {as : List SL.AV}, is.mapM (fun i => SL.cst (ws.getD i 0)) = some as →
    SL.Goods ρ as (is.map (wf ws)) (is.map fun i => wv (ws.getD i 0))
  | [], as, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | w :: ws', as, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    exact ⟨SL.cst_good _ ha, goods_cstM ρ ws has⟩

private theorem goods_snocM {ρ : ℝ} {a : SL.AV} {x : Binary64} {X : ℝ} (h : a.Good ρ x X) : ∀ {as : List SL.AV} {xs : List Binary64} {Xs : List ℝ},
    SL.Goods ρ as xs Xs → SL.Goods ρ (as ++ [a]) (xs ++ [x]) (Xs ++ [X])
  | [], [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, _ :: _, g => ⟨g.1, goods_snocM h g.2⟩

private theorem cst_leM {w : ℕ} {a : SL.AV} (h : SL.cst w = some a) : Fin64 (SL.word w) ∧ |wv w| * 2 ^ 256 ≤ a.m := by
  have g := SL.cst_good (ρ := 1) w h
  have k := g.2.m
  have p0 : a.p = 0 := by
    unfold SL.cst at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h; rw [← h]
    · simp only at h
      split_ifs at h
      simp only [Option.some.injEq] at h; rw [← h]
  rw [p0, pow_zero, mul_one, SL.S_eq] at k
  exact ⟨g.1, k⟩

private theorem good_pM {ρ : ℝ} {m l e p : ℕ} {x : Binary64} {X : ℝ} (fx : Fin64 x) (hm : |X| * 2 ^ 256 ≤ m * ρ ^ p)
    (hl : (l : ℝ) * ρ ^ p ≤ |X| * 2 ^ 256) (he : |val x - X| * 2 ^ 256 ≤ e * ρ ^ p) : (⟨m, l, e, p, 1074⟩ : SL.AV).Good ρ x X :=
  ⟨fx, by rw [SL.S_eq]; exact hm, by rw [SL.S_eq]; exact hl, by rw [SL.S_eq]; exact he, fun h => absurd h (lt_irrefl _)⟩

private theorem low_aux {v q t d e N : ℝ} (h1 : v - q ≤ t) (h2 : t ≤ d + N) (h3 : e ≤ v) {A : ℝ} (h4 : N ≤ A) {M : ℝ} (h5 : M ≤ A) (h6 : A * 8 ≤ e)
    (h7 : 0 < A) (h8 : d ≤ v / 2) : M ≤ q := by linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The rounding errors of a row in units of `ρ^p`. -/
private theorem ker_genM (m : Mode) {cfg : SL.Cfg} {ρ : ℝ} (ok : cfg.Ok ρ) {p : ℕ} (hρ : 1 / 2 ^ 100 ≤ ρ ^ p) {za a1 l : SL.AV} {as rs : List SL.AV}
    {ws : List ℕ} (has : csts ws = some as) {z : Binary64} (hz : za.Good ρ z (val z)) (h1 : |val z| ≤ 1)
    (g1 : a1.Good ρ (wf ws 1) (wv (ws.getD 1 0))) {H P : ℕ} (f0 : Fin64 (SL.word (ws.getD 0 0))) (f2 : Fin64 (SL.word (ws.getD 2 0)))
    (w0 : |wv (ws.getD 0 0)| ≤ 16) (w2 : |wv (ws.getD 2 0)| ≤ 16) (v0 : |wv (ws.getD 0 0)| * 2 ^ 256 ≤ H * ρ ^ p)
    (pP : |val z * wv (ws.getD 2 0)| * 2 ^ 256 ≤ P * ρ ^ p) (big : wv (ws.getD 2 0) = 0 ∨ 1 / 2 ^ 60 ≤ |wv (ws.getD 2 0)|)
    (zb : wv (ws.getD 2 0) = 0 ∨ val z = 0 ∨ 1 / 2 ^ 60 ≤ |val z|)
    (hrs : SL.absRunM cfg lOps (eAVM p H P ++ za :: (as ++ [a1])) = some (l :: rs)) :
    Fin64 (kerVM m (wf ws) z).1 ∧ Fin64 (kerVM m (wf ws) z).2 ∧
      |val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - rowT ws (val z)| * 2 ^ 256 ≤ l.e * ρ ^ l.p ∧
        |val (kerVM m (wf ws) z).2| * 2 ^ 256 ≤ (l.m + l.e : ℕ) * ρ ^ l.p := by
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have t0 : 0 < ρ ^ p := lt_of_lt_of_le (by positivity) hρ
  have tt : (1 : ℝ) / 2 ^ 1000 * 2 ^ 256 ≤ 1 / 2 * ρ ^ p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hρ (by norm_num)); norm_num
  have p16 : |val z * wv (ws.getD 2 0)| ≤ 16 := by
    rw [abs_mul]; have := mul_le_mul h1 w2 (abs_nonneg _) zero_le_one; rwa [one_mul] at this
  have hp0 : val z * wv (ws.getD 2 0) = 0 ∨ (1 / 2 ^ 60 ≤ |val z| ∧ 1 / 2 ^ 60 ≤ |wv (ws.getD 2 0)|) := by
    rcases big with h | h
    · exact .inl (by rw [h, mul_zero])
    · rcases zb with h' | h' | h'
      · exact .inl (by rw [h', mul_zero])
      · exact .inl (by rw [h', zero_mul])
      · exact .inr ⟨h', h⟩
  change |val z * val (wf ws 2)| ≤ 16 at p16
  change |val z * val (wf ws 2)| * 2 ^ 256 ≤ P * ρ ^ p at pP
  change |val (wf ws 0)| * 2 ^ 256 ≤ H * ρ ^ p at v0
  change |val (wf ws 0)| ≤ 16 at w0
  change val z * val (wf ws 2) = 0 ∨ (1 / 2 ^ 60 ≤ |val z| ∧ 1 / 2 ^ 60 ≤ |val (wf ws 2)|) at hp0
  -- the product and its error
  obtain ⟨fp, fe, ve⟩ := twoProdM' m (a := z) (b := wf ws 2) hz.1 f2 (p16.trans (by norm_num)) hp0
  have hη : ∀ v : ℝ, |Model.roundAt fmt v m - v| ≤ |v| / 2 ^ 52 + 1 / 2 ^ 1000 := fun v => by
    have h1 := roundAtM_err m v
    rw [u_val] at h1
    have h2 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
    have h3 : 2 * (1 / 2 ^ 53) * |v| = |v| / 2 ^ 52 := by ring
    linarith only [h1, h2, h3]
  have ep2 := hη (val z * val (wf ws 2))
  have vp := (mulM_spec m (a := z) (b := wf ws 2) hz.1 f2 (p16.trans (by norm_num))).2
  rw [← vp] at ep2
  have e1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  set q := ExecFloat.Binary.mul z (wf ws 2) m with hq
  have p17 : |val q| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub (val q) (val z * val (wf ws 2))
    linarith only [this, ep2, p16, e1000, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2), (by linarith only [p16] : |val z * val (wf ws 2)| / 2 ^ 52 ≤ 1 / 2)]
  have q0 : val q = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val q| := by
    rcases hp0 with h | ⟨b1, b2⟩
    · left; rw [vp, h]; exact roundAtM_of_onGrid m onGrid_zero
    · right
      have b3 := mul_le_mul b1 b2 (by positivity) (abs_nonneg _)
      rw [← abs_mul] at b3
      have := abs_sub_abs_le_abs_sub (val z * val (wf ws 2)) (val q)
      rw [abs_sub_comm] at this
      have n1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 200 := by norm_num
      have n2 : (1 : ℝ) / 2 ^ 200 * 8 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 60) := by norm_num
      exact low_aux this ep2 b3 e1000 n1 n2 (by positivity) (by linarith only [abs_nonneg (val z * val (wf ws 2))])
  obtain ⟨sf1, sf2, sle, sv⟩ := srt_spec (a := wf ws 0) (b := q) f0 fp
  have sb : |val (srt (wf ws 0) q).1| ≤ 2 ^ 64 := by
    unfold srt; split_ifs
    · exact p17.trans (by norm_num)
    · exact w0.trans (by norm_num)
  have sz : val (srt (wf ws 0) q).2 = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (srt (wf ws 0) q).1| := by
    rcases q0 with h | h
    · left
      unfold srt at sle ⊢; split_ifs with h'
      · rw [ite_eq_left h'] at sle; rw [h, abs_zero] at sle; exact abs_eq_zero.1 (le_antisymm sle (abs_nonneg _))
      · exact h
    · right
      unfold srt at sle ⊢; split_ifs with h'
      · exact h
      · rw [ite_eq_right h'] at sle; exact h.trans sle
  obtain ⟨fs, es, ft, et⟩ := f2sM m sf1 sf2 sle sz sb
  rw [sv] at es et
  generalize ht : srt (wf ws 0) q = t at *
  have up : ∀ (n : ℕ) (v x : ℝ), |x| ≤ v / 2 ^ 52 + 1 / 2 ^ 1000 → v * 2 ^ 256 ≤ (n + 1) * ρ ^ p → |x| * 2 ^ 256 ≤ ((n / 2 ^ 52 + 2 : ℕ) : ℝ) * ρ ^ p :=
    fun n v x hx h => by
      have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := n) (b := 2 ^ 52) (by positivity)).le
      push_cast at k ⊢
      have := mul_le_mul_of_nonneg_right hx S0.le
      rw [add_mul] at this
      have k' := mul_le_mul_of_nonneg_right k t0.le
      linarith only [h, k', this, tt]
  have hPE : |val z * val (wf ws 2) - val q| * 2 ^ 256 ≤ ((P / 2 ^ 52 + 2 : ℕ) : ℝ) * ρ ^ p := by
    rw [abs_sub_comm]
    exact up P _ _ ep2 (pP.trans (by linarith only [t0]))
  have hp2 : |val q| * 2 ^ 256 ≤ 2 * P * ρ ^ p + ρ ^ p := by
    have a1 := abs_sub_abs_le_abs_sub (val q) (val z * val (wf ws 2))
    have := mul_le_mul_of_nonneg_right (a1.trans ep2) S0.le
    rw [add_mul, sub_mul] at this
    have h0 := abs_nonneg (val z * val (wf ws 2))
    linarith only [this, tt, pP, h0, mul_nonneg h0 S0.le]
  have hE : |val (wf ws 0) + val q - val (add64M m t.1 t.2)| * 2 ^ 256 ≤ (((H + 2 * P) / 2 ^ 52 + 2 : ℕ) : ℝ) * ρ ^ p := by
    rw [abs_sub_comm]
    refine up _ _ _ es ?_
    have := mul_le_mul_of_nonneg_right (abs_add_le (val (wf ws 0)) (val q)) S0.le
    rw [add_mul] at this
    push_cast
    linarith only [this, hp2, v0]
  have ge : (⟨(H + 2 * P) / 2 ^ 52 + 2, 0, ((H + 2 * P) / 2 ^ 52 + 2) / 2 ^ 52 + 2, p, 1074⟩ : SL.AV).Good ρ (sub64M m t.2 (sub64M m (add64M m t.1 t.2) t.1))
      (val (wf ws 0) + val q - val (add64M m t.1 t.2)) :=
    good_pM ft hE (by rw [Nat.cast_zero, zero_mul]; positivity) (up _ _ _ et (hE.trans (by linarith only [t0])))
  have gp : (⟨P / 2 ^ 52 + 2, 0, 0, p, 1074⟩ : SL.AV).Good ρ (fma64M m z (wf ws 2) (-q)) (val z * val (wf ws 2) - val q) :=
    good_pM fe hPE (by rw [Nat.cast_zero, zero_mul]; positivity) (by rw [ve, sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul])
  have G0 : SL.Goods ρ (eAVM p H P ++ za :: (as ++ [a1]))
      (lIn (wf ws) z (fma64M m z (wf ws 2) (-q)) (sub64M m t.2 (sub64M m (add64M m t.1 t.2) t.1)))
      (lId ws (val z) (val z * val (wf ws 2) - val q) (val (wf ws 0) + val q - val (add64M m t.1 t.2))) :=
    ⟨ge, gp, hz, goods_snocM g1 (goods_cstM ρ ws has)⟩
  have G := SL.goods_get (SL.absRunM_good m ok lOps G0 hrs) (i := 0) rfl
  have g := G.2.e
  have gm := G.2.m
  rw [SL.S_eq, l_idealM] at g gm
  have hl : (kerVM m (wf ws) z).2 = (SL.runM m lOps (lIn (wf ws) z (fma64M m z (wf ws 2) (-q)) (sub64M m t.2 (sub64M m (add64M m t.1 t.2) t.1)))).getD 0 (SL.word 0) := by
    rw [← ht]; rfl
  have hs : (kerVM m (wf ws) z).1 = add64M m t.1 t.2 := by rw [← ht]; rfl
  rw [hl, hs]
  refine ⟨fs, G.1, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) g
    congr 2
    change _ = _ - (rowT ws (val z) - val (wf ws 0) - val z * val (wf ws 2) + _)
    ring
  · have := abs_sub_abs_le_abs_sub (val ((SL.runM m lOps (lIn (wf ws) z (fma64M m z (wf ws 2) (-q)) (sub64M m t.2 (sub64M m (add64M m t.1 t.2) t.1)))).getD 0 (SL.word 0)))
      (rowT ws (val z) - wv (ws.getD 0 0) - val z * wv (ws.getD 2 0) + (val (wf ws 0) + val q - val (add64M m t.1 t.2) + (val z * val (wf ws 2) - val q)))
    have := mul_le_mul_of_nonneg_right this S0.le
    rw [sub_mul] at this
    push_cast
    linarith only [this, g, gm]

private theorem head_someM {l : SL.AV} : ∀ {rs : List SL.AV}, rs.head? = some l → ∃ r, rs = l :: r
  | [], h => absurd h (by simp)
  | r :: rs, h => ⟨rs, by rw [← Option.some.inj h]⟩

private theorem w16M {w : ℕ} {a : SL.AV} (h : SL.cst w = some a) (hm : a.m ≤ 2 ^ 260) : |wv w| ≤ 16 := by
  have : |wv w| * 2 ^ 256 ≤ 2 ^ 260 := (cst_leM h).2.trans (by exact_mod_cast hm)
  exact le_of_mul_le_mul_right (this.trans (le_of_eq (by norm_num))) (by positivity)

/-- What the slope's word must be, for its product with `z` to have an exact error. -/
def c1OK (ws : List ℕ) : Bool :=
  isFinW (ws.getD 2 0) && decide (dq (ws.getD 2 0) = 0 ∨ 1 / 2 ^ 60 ≤ dq (ws.getD 2 0) ∨ dq (ws.getD 2 0) ≤ -(1 / 2 ^ 60))

private theorem dq_wvM {w : ℕ} (h : isFinW w = true) : wv w = dq w := (of_decodes (decodes_dq h)).2

theorem c1OK_spec {ws : List ℕ} (h : c1OK ws = true) : wv (ws.getD 2 0) = 0 ∨ 1 / 2 ^ 60 ≤ |wv (ws.getD 2 0)| := by
  rw [c1OK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [dq_wvM h.1]
  rcases h.2 with h | h | h
  · left; rw [h, Rat.cast_zero]
  · right
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this.trans (le_abs_self _)
  · right
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    rw [abs_of_nonpos (this.trans (by norm_num))]
    linarith only [this]

/-- The bounds of `l`, from those of `z`. -/
def lAVM (za : SL.AV) (ws : List ℕ) : Option SL.AV :=
  match csts ws, SL.cst (ws.getD 1 0), SL.cst (ws.getD 0 0), SL.cst (ws.getD 2 0) with
  | some as, some a1, some h, some c =>
    if h.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260 then
      forceN (za.m * c.m / 2 ^ 256 + 1) fun P => (SL.absRunM oneCfg lOps (eAVM 0 h.m P ++ za :: (as ++ [a1]))).bind (·.head?)
    else none
  | _, _, _, _ => none

/-- Whether the rounding errors of a row are below `Er·2^-256` in every mode, and `l` below `2^51` times that. -/
def kerOKM (za : SL.AV) (ws : List ℕ) (Er : ℕ) : Bool :=
  c1OK ws && match lAVM za ws with
    | some l => decide (l.p = 0 ∧ l.e ≤ Er ∧ l.m + l.e ≤ 2 ^ 51 * Er)
    | none => false

/-- The bounds of `l` in units of `|z|`, for `2^-n ≤ |z| ≤ 2^-k`. -/
def lRelM (k n : ℕ) (ws : List ℕ) : Option SL.AV :=
  match csts ws, SL.cst (ws.getD 1 0), SL.cst (ws.getD 0 0), SL.cst (ws.getD 2 0) with
  | some as, some a1, some h, some c =>
    if h.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260 then
      forceN c.m fun P => forceN (a1.m * 2 ^ n) fun h1 =>
        (SL.absRunM ⟨2 ^ (256 - k), n⟩ lOps
          (eAVM 1 (h.m * 2 ^ n) P ++ ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩ :: (as ++ [⟨h1, 0, 0, 1, 1074⟩]))).bind (·.head?)
    else none
  | _, _, _, _ => none

/-- `kerOKM` relative to `|z|`, `2^-n ≤ |z| ≤ 2^-k`. -/
def relOKM (k n : ℕ) (ws : List ℕ) (Er : ℕ) : Bool :=
  decide (k ≤ 256 ∧ n ≤ 60) && c1OK ws && match lRelM k n ws with
    | some l => decide (l.p = 1 ∧ l.e ≤ Er ∧ l.m + l.e ≤ 2 ^ 51 * Er)
    | none => false

/-- **The rounding errors of a row.** -/
theorem ker_closeM (m : Mode) {za : SL.AV} {ws : List ℕ} {Er : ℕ} (h : kerOKM za ws Er = true) {z : Binary64} (hz : za.Good 1 z (val z))
    (h1 : |val z| ≤ 1) (zb : wv (ws.getD 2 0) = 0 ∨ val z = 0 ∨ 1 / 2 ^ 60 ≤ |val z|) : KerG m ws z (Er / 2 ^ 256) := by
  rw [kerOKM, Bool.and_eq_true] at h
  obtain ⟨hc1, hb⟩ := h
  split at hb
  swap; · exact absurd hb Bool.false_ne_true
  rename_i l hl
  obtain ⟨l0, l1, l2⟩ := of_decide_eq_true hb
  unfold lAVM at hl
  split at hl
  swap; · exact absurd hl (by simp)
  rename_i as a1 a0 c has ha1 h0 hc
  by_cases hm : a0.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260
  swap; · rw [ite_eq_right hm] at hl; exact absurd hl (by simp)
  rw [ite_eq_left hm, forceN_eq, Option.bind_eq_some_iff] at hl
  obtain ⟨rs, hrs, hhd⟩ := hl
  obtain ⟨rs, rfl⟩ := head_someM hhd
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have zm : |val z| * 2 ^ 256 ≤ za.m * 1 ^ za.p := by have := hz.2.m; rwa [SL.S_eq] at this
  rw [one_pow, mul_one] at zm
  have v2 := (cst_leM hc).2
  have g := ker_genM m oneCfg_ok (p := 0) (by norm_num) has hz h1 (SL.cst_good _ ha1) (cst_leM h0).1 (cst_leM hc).1 (w16M h0 hm.1) (w16M hc hm.2)
    (by rw [pow_zero, mul_one]; exact (cst_leM h0).2) (by
      have a := mul_le_mul zm v2 (by positivity) (Nat.cast_nonneg _)
      have k := (Nat.cast_le (α := ℝ)).2 (Nat.lt_div_mul_add (a := za.m * c.m) (b := 2 ^ 256) (by positivity)).le
      push_cast at k ⊢
      rw [abs_mul, pow_zero, mul_one]
      refine le_of_mul_le_mul_right ?_ S0
      linarith only [a, k]) (c1OK_spec hc1) zb hrs
  rw [l0, pow_zero, mul_one, mul_one] at g
  refine ⟨g.1, g.2.1, ?_, ?_⟩
  · rw [le_div_iff₀ S0]
    exact g.2.2.1.trans (by exact_mod_cast l1)
  · rw [← mul_div_assoc, le_div_iff₀ S0]
    exact g.2.2.2.trans (by exact_mod_cast l2)

/-- **The rounding errors next to a zero**, relative to `|z|`. -/
theorem ker_relM (m : Mode) {k n : ℕ} {ws : List ℕ} {Er : ℕ} (h : relOKM k n ws Er = true) {z : Binary64} (fz : Fin64 z)
    (z1 : |val z| ≤ 1 / 2 ^ k) (z2 : 1 / 2 ^ n ≤ |val z|) : KerG m ws z (|val z| * (Er / 2 ^ 256)) := by
  rw [relOKM, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hn⟩, hc1⟩, hb⟩ := h
  split at hb
  swap; · exact absurd hb Bool.false_ne_true
  rename_i l hl
  obtain ⟨l0, l1, l2⟩ := of_decide_eq_true hb
  unfold lRelM at hl
  split at hl
  swap; · exact absurd hl (by simp)
  rename_i as a1 a0 c has ha1 h0 hc
  by_cases hm : a0.m ≤ 2 ^ 260 ∧ c.m ≤ 2 ^ 260
  swap; · rw [ite_eq_right hm] at hl; exact absurd hl (by simp)
  rw [ite_eq_left hm, forceN_eq, forceN_eq, Option.bind_eq_some_iff] at hl
  obtain ⟨rs, hrs, hhd⟩ := hl
  obtain ⟨rs, rfl⟩ := head_someM hhd
  have S0 : (0 : ℝ) < 2 ^ 256 := by positivity
  have k1 : (1 : ℝ) / 2 ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hz1 := z1.trans k1
  have low : 1 ≤ |val z| * 2 ^ n := by rwa [div_le_iff₀ (by positivity)] at z2
  have lift : ∀ {x : ℝ} {m : ℕ}, x ≤ m → x ≤ ((m * 2 ^ n : ℕ) : ℝ) * |val z| ^ 1 := fun {x m} hx => by
    refine hx.trans ?_
    have := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) m)
    push_cast; rw [pow_one]; linarith only [this]
  have ok : (⟨2 ^ (256 - k), n⟩ : SL.Cfg).Ok |val z| := by
    refine ⟨abs_nonneg _, hz1, ?_, .inr low⟩
    rw [SL.S_eq]
    have e : (2 : ℝ) ^ 256 = 2 ^ k * 2 ^ (256 - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    have := mul_le_mul_of_nonneg_right z1 S0.le
    refine this.trans (le_of_eq ?_)
    push_cast; rw [e]; field_simp
  have g := ker_genM m ok (p := 1) (by
      rw [pow_one]
      refine le_trans ?_ z2
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (hn.trans (by norm_num)))) has
    (za := ⟨2 ^ 256, 2 ^ 256, 0, 1, 1074⟩) (good_pM fz (by rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_two]) (by rw [pow_one, mul_comm, Nat.cast_pow, Nat.cast_two])
      (by rw [sub_self, abs_zero, zero_mul, Nat.cast_zero, zero_mul])) hz1
    (good_pM (cst_leM ha1).1 (lift (cst_leM ha1).2) (by rw [Nat.cast_zero, zero_mul]; positivity)
      (by rw [show val (wf ws 1) - wv (ws.getD 1 0) = 0 from sub_self _, abs_zero, zero_mul, Nat.cast_zero, zero_mul]))
    (cst_leM h0).1 (cst_leM hc).1 (w16M h0 hm.1) (w16M hc hm.2) (lift (cst_leM h0).2) (by
      have := mul_le_mul_of_nonneg_left (cst_leM hc).2 (abs_nonneg (val z))
      rw [abs_mul, pow_one]; linarith only [this]) (c1OK_spec hc1)
      (.inr (.inr ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans z2))) hrs
  rw [l0, pow_one] at g
  refine ⟨g.1, g.2.1, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ S0]
    have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 l1) (abs_nonneg (val z))
    linarith only [this, g.2.2.1]
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ S0]
    have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 l2) (abs_nonneg (val z))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    linarith only [this, g.2.2.2]

end Mathri.Special.BesselJ.F64
