/-
The kernels of `mathri_asin_cr` and `mathri_acos_cr` on cells of `x²` (`Mathri.Atan.Geo.ops9`, `ops9c`) with each
operation rounded in the mode `m`: `s + L` is within `12.3·2^-53·|L|` of the function, and a small part of `|s|`
(`ker9M`, `ker9cM`), if the rows of the table pass (`rowOK9M`, `rowOK9cM`). `testM`: what the rounding test accepts
is the function rounded in `m`. The proofs follow `Mathri.Atan.F64.CR.GeoSpec`, for round-to-nearest.
-/
module

public import Mathri.Atan.F64.CR.GeoSpec
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Kernel
public import Mathri.F64.Directed
import Mathri.Atan.F64.NoFma.GeoSpec
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.ModeZiv
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Atan.Cell

open Mathri.IR Mathri.F64 Mathri.Atan.Geo Mathri.ArcGeo Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The row -/

/-- `1 - 2^-53 - x²`, rounded once in `m`. -/
noncomputable def uFM (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-x) x (SL.word 0x3fefffffffffffff) m

private theorem big20 {v : ℝ} (h : |v| ≤ 2 ^ 20) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- **The reduction**: the row read is that of a cell of `x²`, in every mode. -/
theorem red_specF (m : Mode) {A : Anch} (hA : Std A) (has : A.asn = true) {x : Binary64}
    (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p < A.N, A.In p (val x ^ 2) ∧ (rowJ true (uFM m x)).toNat = rowOf true p := by
  have hsq := sq_nonneg (val x)
  simp only [xMax, ↓reduceIte] at hx
  obtain ⟨f1, v1⟩ := w_pred
  have h0 : 0 ≤ 1 - 1 / 2 ^ 53 - val x ^ 2 := by linarith only [hx]
  have e : val (-x) * val x + val (SL.word 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 - val x ^ 2 := by
    rw [val_neg fx, v1]; ring
  obtain ⟨fu, vu⟩ := fmaM_val m (neg_fin fx) fx f1 (big20 (by
    rw [e, abs_of_nonneg h0]; linarith only [hsq]))
  rw [e] at vu
  have eu := rndM200 m (1 - 1 / 2 ^ 53 - val x ^ 2)
  rw [← vu, abs_of_nonneg h0] at eu
  have hy1 : val (uFM m x) < 1 := by
    have g1 : OnGrid (1 - 1 / 2 ^ 53 : ℝ) := v1 ▸ onGrid_val f1
    have h2 : val (uFM m x) ≤ 1 - 1 / 2 ^ 53 := by
      unfold uFM; rw [vu]
      exact (roundAtM_between m onGrid_zero g1 h0 (by linarith only [hsq])).2
    exact h2.trans_lt (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 eu
  unfold uFM at hy1 ⊢
  have k := cell_asin hA has hx fu hy1 (by linarith only [e1, hsq, hx]) (by linarith only [e2, hsq, hx])
  rwa [has] at k

/-- What the kernels start from in the mode `m`. -/
noncomputable def inputsF (m : Mode) (cs : List Col) (x : Binary64) : List Binary64 :=
  (cs.map (·.at (rowJ true (uFM m x)))).reverse ++ [x]

/-- The error of `t`, times `2^256`. -/
def eTF (T : ℕ) : ℕ := T >>> 52 + 2 ^ 60

/-- The row an input of the fast path reads, and what holds there. -/
theorem row_factsF (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {ok : ℕ → List ℕ → Bool} {cs : List Col} (hT : TabOKc A ok cs)
    (hok : ∀ p w ws, ok p (w :: ws) = true → wsOK A w ws = true) (hl : 1 ≤ cs.length)
    {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p w ws, (w :: ws).length = cs.length ∧ ok p (w :: ws) = true ∧
      (cs.map (·.at (rowJ true (uFM m x)))) = (w :: ws).map SL.word ∧ wsOK A w ws = true ∧
      (let t := ExecFloat.Binary.fma x x (-SL.word w) m
       Fin64 t ∧ |val t - (val x ^ 2 - val (SL.word w))| ≤
        1 / 2 ^ 52 * |val x ^ 2 - val (SL.word w)| + 1 / 2 ^ 200) ∧
      |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
      |val x * pv (ws.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)) -
        Real.arcsin (val x)| * 2 ^ 256 ≤ rowB A p w ws * |val x| := by
  obtain ⟨p, hp, hW, hr⟩ := red_specF m hS ha fx hx
  obtain ⟨r1, r2⟩ := cellOf_rowOf true (p := p) (by have := hS.N ▸ hp; rwa [ha] at this)
  have hrow := hT.2 (rowOf true p) (by rw [ha]; exact r1)
  rw [ha, r2] at hrow
  have hlen : (rowWs cs (rowOf true p)).length = cs.length := by simp [rowWs]
  have hi : (cs.map (·.at (rowJ true (uFM m x)))) = (rowWs cs (rowOf true p)).map SL.word := by
    unfold rowWs
    rw [List.map_map]
    refine List.map_congr_left fun c hc' => ?_
    have := List.all_eq_true.1 hT.1 c hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq, ha] at this
    rw [col_at (by unfold nR; split_ifs <;> norm_num) this.1.1 this.1.2 this.2 (by rw [hr]; exact r1), hr]
    rfl
  generalize rowWs cs (rowOf true p) = ws at hrow hlen hi
  match ws, hlen, hrow, hi with
  | [], h, _, _ => simp at h; omega
  | w :: cw, hlen, hrow, hi =>
    have hws := hok _ _ _ hrow
    obtain ⟨⟨fw, hwb⟩, -, a1, a2⟩ := ws_spec hA hS.le hp hws hW
    rw [ha] at a2
    simp only [F, ↓reduceIte] at a2
    refine ⟨p, w, cw, hlen, hrow, hi, hws, ?_, a1, a2⟩
    have e : val x * val x + val (-SL.word w) = val x ^ 2 - val (SL.word w) := by rw [val_neg fw]; ring
    have hsq := sq_nonneg (val x)
    simp only [xMax, ↓reduceIte] at hx
    obtain ⟨ft, vt⟩ := fmaM_val m fx fx (neg_fin fw) (big20 (by
      rw [e]; have := abs_sub (val x ^ 2) (val (SL.word w)); rw [abs_of_nonneg hsq] at this
      linarith only [this, hx, hwb]))
    rw [e] at vt
    refine ⟨ft, ?_⟩
    rw [vt]
    have := rndM200 m (val x ^ 2 - val (SL.word w))
    norm_num at this ⊢; exact this

/-! ## The checks -/

/-- `SL.absRunM`, each step evaluated before the next. -/
def absRunFM (c : SL.Cfg) : List SL.Op → List SL.AV → Option (List SL.AV)
  | [], as => some as
  | o :: os, as => (o.avM c as).bind fun bs => Row.forceAVs (bs ++ as) (absRunFM c os)

theorem absRunFM_eq (c : SL.Cfg) : ∀ (os : List SL.Op) (as : List SL.AV), absRunFM c os as = SL.absRunM c os as
  | [], _ => rfl
  | o :: os, as => by
    simp only [absRunFM, SL.absRunM, Row.forceAVs_eq, absRunFM_eq c os, Option.bind_eq_bind]

/-- `runNM` for the kernel: `mid` on `t` and the row `ws`. -/
def runFM (T : ℕ) (mid : List SL.Op) (ws : List ℕ) : Option (List SL.AV) :=
  (avWs ws.reverse).bind fun as => Row.forceAVs (avTE T (eTF T) :: (as ++ [avX 0])) (absRunFM (cfgR (2 ^ 256)) mid)

theorem runFM_eq (T : ℕ) (mid : List SL.Op) (ws : List ℕ) :
    runFM T mid ws = runNM (2 ^ 256) T (eTF T) [] mid ws := by
  simp only [runFM, runNM, Row.forceAVs_eq, absRunFM_eq, List.nil_append]

/-- `q` is within `6.2·2^-53` of what it stands for, relatively, and of ordinary size. -/
def qOKM (q : SL.AV) : Bool := decide (q.p = 0) && decide (q.e * (10 * 2 ^ 53) ≤ 62 * q.l) && decide (q.m ≤ 2 ^ 276)

/-- What `asin` asks of a row. -/
def rowOK9M (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && decide (2 ^ 255 ≤ num 256 c0) &&
    decide ((rowB A p w (c0 :: cs) : ℤ) * 2 ^ 61 ≤ num 256 c0) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runFM T mid9 ws with
      | some (L :: pl :: s :: _ :: q :: _) => qOKM q && decide (L.m + L.e ≤ 2 ^ 256) &&
          decide (pl.e = 0) && decide (pl.p = 1) && decide ((pl.m : ℤ) * 2 ^ 50 ≤ num 256 c0) &&
          decide (s.e = 0) && decide (s.m ≤ 2 ^ 258)
      | _ => false)
  | _ => false

/-- What `acos` asks of a row. -/
def rowOK9cM (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && decide (rowB A p w (c0 :: cs) * 5 ≤ 2 ^ 197) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runFM T mid9c ws with
      | some (L :: g :: _ :: _ :: s :: _ :: _ :: _ :: q :: _) => qOKM q && decide (L.m + L.e ≤ 2 ^ 256) &&
          decide (g.p = 0) && decide (g.e ≤ 2 ^ 156) && decide (g.m + g.e ≤ 2 ^ 206) &&
          decide (s.e = 0) && decide (s.m ≤ 2 ^ 258)
      | _ => false)
  | _ => false

/-! ## What the operations are -/

set_option maxRecDepth 8000 in
private theorem run9M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x : Binary64) (h : cs.length = 9) :
    let t := ExecFloat.Binary.fma x x (-SL.word w) m
    let l := SL.runM m mid9 (startN (w :: c0 :: cs) t [] x)
    SL.runM m ops9 ((w :: c0 :: cs).reverse.map SL.word ++ [x]) = l ∧
      l.getD 0 (SL.word 0) =
        ExecFloat.Binary.fma (ExecFloat.Binary.mul x t m) (l.getD 4 (SL.word 0)) (l.getD 1 (SL.word 0)) m ∧
      l.getD 3 (SL.word 0) = ExecFloat.Binary.mul x t m := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [mid9, ops9, startN, List.drop, SL.runM, SL.Op.evalM, SL.Arg.get, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]

set_option maxRecDepth 8000 in
private theorem run9cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x : Binary64) (h : cs.length = 9) :
    let t := ExecFloat.Binary.fma x x (-SL.word w) m
    let l := SL.runM m mid9c (startN (w :: c0 :: cs) t [] x)
    SL.runM m ops9c ((w :: c0 :: cs).reverse.map SL.word ++ [x]) = l ∧
      l.getD 0 (SL.word 0) =
        ExecFloat.Binary.fma (-(ExecFloat.Binary.mul x t m)) (l.getD 8 (SL.word 0)) (l.getD 1 (SL.word 0)) m ∧
      l.getD 7 (SL.word 0) = ExecFloat.Binary.mul x t m := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [mid9c, ops9c, startN, List.drop, SL.runM, SL.Op.evalM, SL.Arg.get, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ]

private theorem ideal9M (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t : Binary64) (T : ℝ) (h : cs.length = 9) :
    let Is := SL.irunM m mid9 (startN (w :: c0 :: cs) t [] x) (startNI (w :: c0 :: cs) T [] (val x))
    let l := SL.runM m mid9 (startN (w :: c0 :: cs) t [] x)
    Is.getD 4 0 = pv (cs.map fun c => val (SL.word c)) T ∧ Is.getD 2 0 = val (l.getD 2 (SL.word 0)) ∧
      Is.getD 1 0 = val x * val (SL.word c0) - val (l.getD 2 (SL.word 0)) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨?_, rfl, rfl⟩
    simp only [mid9, ops9, startN, startNI, List.drop, SL.irunM, SL.Op.idealM, SL.Arg.ideal,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
    ring

private theorem ideal9cM (m : Mode) (w c0 : ℕ) (cs : List ℕ) (x t : Binary64) (T : ℝ) (h : cs.length = 9) :
    let Is := SL.irunM m mid9c (startN (w :: c0 :: cs) t [] x) (startNI (w :: c0 :: cs) T [] (val x))
    let l := SL.runM m mid9c (startN (w :: c0 :: cs) t [] x)
    Is.getD 8 0 = pv (cs.map fun c => val (SL.word c)) T ∧ Is.getD 4 0 = val (l.getD 4 (SL.word 0)) ∧
      val (l.getD 4 (SL.word 0)) + Is.getD 1 0 = val (SL.word 0x3ff921fb54442d18) +
        val (SL.word 0x3c91a62633145c07) - val x * val (SL.word c0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨?_, rfl, ?_⟩
    · simp only [mid9c, ops9c, startN, startNI, List.drop, SL.irunM, SL.Op.idealM, SL.Arg.ideal,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
      ring
    · simp only [mid9c, ops9c, startN, startNI, List.drop, SL.irunM, SL.runM, SL.Op.idealM, SL.Arg.ideal,
        SL.Op.evalM, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      ring

/-! ## The error of `L` -/

private theorem q_specM {ρ : ℝ} {a : SL.AV} {q : Binary64} {Q : ℝ} (h : qOKM a = true) (H : a.Good ρ q Q) :
    Fin64 q ∧ |val q - Q| ≤ 62 / 10 / 2 ^ 53 * |Q| ∧ |Q| ≤ 2 ^ 20 := by
  simp only [qOKM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, he⟩, hm⟩ := h
  obtain ⟨f, H⟩ := H
  have h1 := H.e; have h2 := H.l; have h3 := H.m
  rw [hp, pow_zero, mul_one, SL.S_eq] at h1 h2 h3
  have he' : (a.e : ℝ) * (10 * 2 ^ 53) ≤ 62 * a.l := by exact_mod_cast he
  have hm' : (a.m : ℝ) ≤ 2 ^ 20 * 2 ^ 256 := by
    have : a.m ≤ 2 ^ 20 * 2 ^ 256 := hm.trans (by norm_num)
    exact_mod_cast this
  refine ⟨f, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at h1 h2 he' ⊢; linarith only [h1, h2, he']
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    exact h3.trans hm'

private theorem pm' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- **The error of `L`**, relative to `L`, for roundings in any mode. -/
private theorem geo_realM {x T t m q Q G L : ℝ} (hx : |x| ≤ 2) (hQ : |Q| ≤ 2 ^ 20)
    (et : |t - T| ≤ 1 / 2 ^ 52 * |T| + 1 / 2 ^ 200)
    (em : |m - x * t| ≤ 1 / 2 ^ 52 * |x * t| + 1 / 2 ^ 200)
    (eq : |q - Q| ≤ 62 / 10 / 2 ^ 53 * |Q|)
    (eL : |L - (m * q + G)| ≤ 1 / 2 ^ 52 * |m * q + G| + 1 / 2 ^ 200) :
    |L - (x * (T * Q) + G)| ≤ 1221 / 100 / 2 ^ 53 * |L| + 1021 / 100 / 2 ^ 53 * |G| + 1 / 2 ^ 170 := by
  have a0 := abs_nonneg (x * T)
  have hxt : |x * (t - T)| ≤ 1 / 2 ^ 52 * |x * T| + 1 / 2 ^ 199 := by
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul_of_nonneg_left et (abs_nonneg x)
    have k2 := mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    linarith only [k1, k2]
  have hxt2 : |x * t| ≤ |x * T| + |x * (t - T)| := by
    have := abs_add_le (x * T) (x * (t - T)); rwa [show x * T + x * (t - T) = x * t by ring] at this
  have hm : |m - x * T| ≤ 4000001 / 1000000 / 2 ^ 53 * |x * T| + 3 / 2 ^ 199 := by
    have := abs_add_le (m - x * t) (x * (t - T))
    rw [show m - x * t + x * (t - T) = m - x * T by ring] at this
    linarith only [this, em, hxt, hxt2, a0]
  have hQ0 := abs_nonneg Q
  have hq : |q| ≤ 1000001 / 1000000 * |Q| := by
    have := abs_le_of_sub eq; linarith only [this, hQ0]
  have hP0 : 0 ≤ |x * T| * |Q| := mul_nonneg a0 hQ0
  have hM : |m * q - x * (T * Q)| ≤ 102001 / 10000 / 2 ^ 53 * (|x * T| * |Q|) + 1 / 2 ^ 177 := by
    have e : m * q - x * (T * Q) = (m - x * T) * q + x * T * (q - Q) := by ring
    have k := abs_add_le ((m - x * T) * q) (x * T * (q - Q))
    have k1 : |(m - x * T) * q| ≤
        (4000001 / 1000000 / 2 ^ 53 * |x * T| + 3 / 2 ^ 199) * (1000001 / 1000000 * |Q|) := pm' hm hq
    have k2 : |x * T * (q - Q)| ≤ |x * T| * (62 / 10 / 2 ^ 53 * |Q|) := pm' le_rfl eq
    rw [e]
    linarith only [k, k1, k2, hP0, hQ]
  have hPe : |x * (T * Q)| = |x * T| * |Q| := by rw [← mul_assoc, abs_mul]
  rw [← hPe] at hM
  have hP := abs_nonneg (x * (T * Q))
  have hPM : |x * (T * Q)| ≤ 1000001 / 1000000 * |m * q| + 1 / 2 ^ 176 := by
    have := abs_sub_abs_le_abs_sub (x * (T * Q)) (m * q)
    rw [abs_sub_comm] at this
    linarith only [this, hM, hP]
  have hL0 := abs_nonneg L
  have hMG : |m * q + G| ≤ 1000001 / 1000000 * |L| + 1 / 2 ^ 199 := by
    have := abs_sub_abs_le_abs_sub (m * q + G) L
    rw [abs_sub_comm] at this
    linarith only [this, eL, hL0]
  have hMa : |m * q| ≤ |m * q + G| + |G| := by
    have := abs_sub (m * q + G) G; rwa [add_sub_cancel_right] at this
  have k := abs_add_le (L - (m * q + G)) (m * q - x * (T * Q))
  rw [show L - (m * q + G) + (m * q - x * (T * Q)) = L - (x * (T * Q) + G) by ring] at k
  linarith only [k, eL, hM, hPM, hMG, hMa, hL0, abs_nonneg G]

/-! ## The kernels -/

/-- The words of a row as numbers. -/
private theorem c_val {A : Anch} {w : ℕ} {cs : List ℕ} (h : wsOK A w cs = true) (c : ℕ) (hc : c ∈ cs) :
    Fin64 (SL.word c) ∧ val (SL.word c) = (num 256 c : ℝ) / 2 ^ 256 := by
  simp only [wsOK, Bool.and_eq_true] at h
  exact num_val (List.all_eq_true.1 h.2 c hc)

private theorem num_mul {n : ℤ} {c : ℝ} (h : c = (n : ℝ) / 2 ^ 256) : (n : ℝ) = c * 2 ^ 256 := by
  rw [h]; field_simp

private theorem R_one {x : ℝ} (h : |x| ≤ 1) : |x| * 2 ^ 256 ≤ ((2 ^ 256 : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ 256) h

private theorem eTF_le {T : ℕ} {τ t : ℝ} (hτ : |τ| * 2 ^ 256 ≤ T) (h : |t - τ| ≤ 1 / 2 ^ 52 * |τ| + 1 / 2 ^ 200) :
    |t - τ| * 2 ^ 256 ≤ eTF T := by
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((T >>> 52 : ℕ) : ℝ) := ⟨_, rfl⟩
  have h2 : (T : ℝ) ≤ (r + 1) * 2 ^ 52 := by
    have : T ≤ (T >>> 52 + 1) * 2 ^ 52 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hr]; exact_mod_cast this
  have e : ((eTF T : ℕ) : ℝ) = r + 2 ^ 60 := by unfold eTF; rw [hr]; push_cast; norm_num
  rw [e]
  norm_num at h1 h2 hτ ⊢
  linarith only [h1, h2, hτ]

private theorem weakM (m : Mode) (z : ℝ) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 200 := by
  have := rndM200 m z; norm_num at this ⊢; exact this

private theorem goods_nil {ρ : ℝ} {b : SL.AV} {y : Binary64} {Y : ℝ} (h : b.Good ρ y Y) :
    SL.Goods ρ ([] ++ [b]) ([] ++ [y]) ([] ++ [Y]) := ⟨h, trivial⟩

/-- **The kernel of `asin`** in the mode `m`. -/
theorem ker9M (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9M A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.runM m ops9 (inputsF m (cols9 T U) x)
    let s := vs.getD 2 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧ 1 / 2 ^ 70 ≤ |val s| ∧
      |val s + val L - Real.arcsin (val x)| ≤ 1223 / 100 / 2 ^ 53 * |val L| + 9 / 10 / 2 ^ 60 * |val s| := by
  obtain ⟨p, w, ws, hlen, hrow, hi, -, ⟨ft, et⟩, a1, a2⟩ := row_factsF m hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9M] at h
      | _ :: _ => simp only [rowOK9M, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) fx hx
  match ws, hlen, hrow, a2 with
  | [], h, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2 =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  obtain ⟨r1, r2, r3⟩ := run9M m w c0 cs x hl9
  unfold inputsF
  dsimp only at r1 r2 r3 ft et a1 a2 ⊢
  rw [hi, ← List.map_reverse, r1]
  set t := ExecFloat.Binary.fma x x (-SL.word w) m
  set Tv := val x ^ 2 - val (SL.word w)
  simp only [rowOK9M, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hws, hc0⟩, hB⟩, hrow⟩ := hrow
  have hv : val (SL.word c0) = (num 256 c0 : ℝ) / 2 ^ 256 := (c_val hws c0 (by simp)).2
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL apl as _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hq, hL⟩, hpe⟩, hpp⟩, hpm⟩, hse⟩, hsm⟩ := hrow
  have G := runNM_good m ((runFM_eq ..).symm.trans hrun) fx ft h1 h0 (R_one h1) a1 (eTF_le a1 et) (zv := []) (zi := []) goods_nil
  obtain ⟨i4, i2, i1⟩ := ideal9M m w c0 cs x t Tv hl9
  have G4 := goods_at G (i := 4) rfl
  have G2 := goods_at G (i := 2) rfl
  have G1 := goods_at G (i := 1) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨G3, -⟩ := goods_at G (i := 3) rfl
  rw [i4] at G4
  rw [i2] at G2
  rw [i1] at G1
  set l := SL.runM m mid9 (startN (w :: c0 :: cs) t [] x)
  have hρ0 := abs_nonneg (val x)
  obtain ⟨fq, eq, bQ⟩ := q_specM hq G4
  obtain ⟨fL, bL⟩ := size_spec hρ0 h1 hL G0
  obtain ⟨fs, bs⟩ := size_spec (n := 258) hρ0 h1 (by rw [hse]; exact hsm) G2
  obtain ⟨fpl, Hpl⟩ := G1
  have epl := Hpl.e
  have mpl := Hpl.m
  rw [hpe, Nat.cast_zero, zero_mul, SL.S_eq] at epl
  rw [hpp, pow_one, SL.S_eq] at mpl
  set s := l.getD 2 (SL.word 0)
  set L := l.getD 0 (SL.word 0)
  set pl := l.getD 1 (SL.word 0)
  set q := l.getD 4 (SL.word 0)
  rw [r3] at G3
  have hc1 : 1 / 2 ≤ val (SL.word c0) := by
    rw [hv, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 255 ≤ (num 256 c0 : ℝ) := by exact_mod_cast hc0
    calc (1 : ℝ) / 2 * 2 ^ 256 = 2 ^ 255 := by ring
      _ ≤ _ := this
  set c := val (SL.word c0)
  have hc := num_mul hv
  -- `s + pl = x·c_0`
  have hpl : val pl = val x * c - val s := by
    have : |val pl - (val x * c - val s)| ≤ 0 :=
      le_of_mul_le_mul_right (epl.trans_eq (zero_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hplb : |val pl| ≤ c * |val x| / 2 ^ 50 := by
    rw [hpl]
    have h2 : (apl.m : ℝ) * 2 ^ 50 ≤ c * 2 ^ 256 := by rw [← hc]; exact_mod_cast hpm
    have h3 := mul_le_mul_of_nonneg_right h2 hρ0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at mpl h3 ⊢; linarith only [mpl, h3]
  have hB' : |val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arcsin (val x)| ≤
      c * |val x| / 2 ^ 61 := by
    rw [List.map_cons, pv] at a2
    have h2 : (rowB A p w (c0 :: cs) : ℝ) * 2 ^ 61 ≤ c * 2 ^ 256 := by rw [← hc]; exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_right h2 hρ0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h3 ⊢; linarith only [a2, h3]
  have hxc : |val x * c| = c * |val x| := by
    rw [abs_mul, abs_of_pos (by linarith only [hc1] : 0 < c), mul_comm]
  have hcx0 : 1 / 2 * |val x| ≤ c * |val x| := mul_le_mul_of_nonneg_right hc1 hρ0
  have hs1 : c * |val x| ≤ |val s| + c * |val x| / 2 ^ 50 := by
    have := abs_add_le (val s) (val pl)
    rw [show val s + val pl = val x * c by rw [hpl]; ring, hxc] at this
    linarith only [this, hplb]
  have hTv : |Tv| ≤ 2 ^ 17 := by
    obtain ⟨⟨fw, hwb⟩, -⟩ := (show (Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536) ∧ True from
      ⟨by
        simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at hws
        obtain ⟨⟨⟨-, hw⟩, hwb⟩, -⟩ := hws
        obtain ⟨fw, vw⟩ := num_val hw
        refine ⟨fw, ?_⟩
        rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
        have : |(num 64 w : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hwb
        norm_num at this ⊢; exact this, trivial⟩)
    have a := abs_sub (val x ^ 2) (val (SL.word w))
    have b : |val x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1
    norm_num; linarith only [a, b, hwb]
  have ht2 : |val t| ≤ 2 ^ 18 := by
    have := abs_le_of_sub et; norm_num at this hTv ⊢; linarith only [this, hTv]
  have hxt : |val x * val t| ≤ 1 * 2 ^ 18 := pm' h1 ht2
  obtain ⟨-, vm⟩ := mulM_spec m fx ft (big20 (hxt.trans (by norm_num)))
  have em := weakM m (val x * val t)
  rw [← vm] at em
  have hmb : |val (ExecFloat.Binary.mul x t m)| ≤ 2 ^ 19 := by
    have := abs_le_of_sub em; norm_num at this hxt ⊢; linarith only [this, hxt]
  have hqb : |val q| ≤ 2 ^ 21 := by
    have := abs_le_of_sub eq; norm_num at this bQ ⊢; linarith only [this, bQ]
  have hplb2 : |val pl| ≤ 1 := by
    have : c * |val x| ≤ 9 := by
      have := abs_le.1 (show |val s| ≤ 8 from by
        refine le_of_mul_le_mul_right (bs.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num)
      have h9 := abs_le.2 this
      linarith only [hs1, h9, hcx0, hρ0]
    linarith only [hplb, this]
  obtain ⟨-, vL⟩ := fmaM_val m G3 fq fpl (by
    refine (abs_add_le _ _).trans ?_
    have := pm' hmb hqb
    have b : (2 : ℝ) ^ 41 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this b ⊢; linarith only [this, hplb2, b])
  have eL := weakM m (val (ExecFloat.Binary.mul x t m) * val q + val pl)
  rw [← vL, ← r2] at eL
  have E := geo_realM (h1.trans (by norm_num)) bQ et em eq eL
  refine ⟨fs, fL, ?_, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (bs.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  · exact le_of_mul_le_mul_right (bL.trans_eq (one_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
  · linarith only [hs1, hcx0, h0]
  · have e : val s + val L - Real.arcsin (val x) =
        (val L - (val x * (Tv * pv (cs.map fun c => val (SL.word c)) Tv) + val pl)) +
          (val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arcsin (val x)) := by
      rw [hpl]; ring
    have k := abs_add_le (val L - (val x * (Tv * pv (cs.map fun c => val (SL.word c)) Tv) + val pl))
      (val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arcsin (val x))
    rw [e]
    linarith only [k, E, hB', hplb, hs1, hcx0, h0, abs_nonneg (val L)]

/-- **The kernel of `acos`** in the mode `m`. -/
theorem ker9cM (m : Mode) {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9cM A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.runM m ops9c (inputsF m (cols9 T U) x)
    let s := vs.getD 4 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧
      |val s + val L - Real.arccos (val x)| ≤ 1223 / 100 / 2 ^ 53 * |val L| + 9 / 10 / 2 ^ 61 := by
  obtain ⟨p, w, ws, hlen, hrow, hi, -, ⟨ft, et⟩, a1, a2⟩ := row_factsF m hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9cM] at h
      | _ :: _ => simp only [rowOK9cM, Bool.and_eq_true] at h; exact h.1.1)
    (by simp [cols9]) fx hx
  match ws, hlen, hrow, a2 with
  | [], h, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2 =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  obtain ⟨r1, r2, r3⟩ := run9cM m w c0 cs x hl9
  unfold inputsF
  dsimp only at r1 r2 r3 ft et a1 a2 ⊢
  rw [hi, ← List.map_reverse, r1]
  set t := ExecFloat.Binary.fma x x (-SL.word w) m
  set Tv := val x ^ 2 - val (SL.word w)
  simp only [rowOK9cM, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hws, hB⟩, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL ag _ _ as _ _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hq, hL⟩, hgp⟩, hge⟩, hgm⟩, hse⟩, hsm⟩ := hrow
  have G := runNM_good m ((runFM_eq ..).symm.trans hrun) fx ft h1 h0 (R_one h1) a1 (eTF_le a1 et) (zv := []) (zi := []) goods_nil
  obtain ⟨i8, i4, i1⟩ := ideal9cM m w c0 cs x t Tv hl9
  have G8 := goods_at G (i := 8) rfl
  have G4 := goods_at G (i := 4) rfl
  have G1 := goods_at G (i := 1) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨G7, -⟩ := goods_at G (i := 7) rfl
  rw [i8] at G8
  rw [i4] at G4
  set l := SL.runM m mid9c (startN (w :: c0 :: cs) t [] x)
  have hρ0 := abs_nonneg (val x)
  obtain ⟨fq, eq, bQ⟩ := q_specM hq G8
  obtain ⟨fL, bL⟩ := size_spec hρ0 h1 hL G0
  obtain ⟨fs, bs⟩ := size_spec (n := 258) hρ0 h1 (by rw [hse]; exact hsm) G4
  obtain ⟨fg, bg⟩ := size_spec hρ0 h1 hgm G1
  have eg := G1.2.e
  rw [hgp, pow_zero, mul_one, SL.S_eq] at eg
  set gi := (SL.irunM m mid9c (startN (w :: c0 :: cs) t [] x) (startNI (w :: c0 :: cs) Tv [] (val x))).getD 1 0
  set s := l.getD 4 (SL.word 0)
  set L := l.getD 0 (SL.word 0)
  set g := l.getD 1 (SL.word 0)
  set q := l.getD 8 (SL.word 0)
  rw [r3] at G7
  set c := val (SL.word c0)
  have hg : |val g - gi| ≤ 1 / 2 ^ 100 := by
    have h2 : (ag.e : ℝ) ≤ 2 ^ 156 := by exact_mod_cast hge
    refine le_of_mul_le_mul_right (eg.trans (h2.trans ?_)) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  have hgb : |val g| ≤ 1 / 2 ^ 50 := by
    refine le_of_mul_le_mul_right (bg.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  have hB' : |val x * (c + Tv * pv (cs.map fun c => val (SL.word c)) Tv) - Real.arcsin (val x)| ≤
      8 / 10 / 2 ^ 61 := by
    rw [List.map_cons, pv] at a2
    have h2 : (rowB A p w (c0 :: cs) : ℝ) * 5 ≤ 2 ^ 197 := by exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (rowB A p w (c0 :: cs)))
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h2 h3 ⊢; linarith only [a2, h2, h3]
  have hTv : |Tv| ≤ 2 ^ 17 := by
    have hwb : |val (SL.word w)| ≤ 65536 := by
      simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at hws
      obtain ⟨⟨⟨-, hw⟩, hwb⟩, -⟩ := hws
      rw [(num_val hw).2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
      have : |(num 64 w : ℝ)| ≤ 2 ^ 80 := by exact_mod_cast hwb
      norm_num at this ⊢; exact this
    have a := abs_sub (val x ^ 2) (val (SL.word w))
    have b : |val x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1
    norm_num; linarith only [a, b, hwb]
  have ht2 : |val t| ≤ 2 ^ 18 := by
    have := abs_le_of_sub et; norm_num at this hTv ⊢; linarith only [this, hTv]
  have hxt : |val x * val t| ≤ 1 * 2 ^ 18 := pm' h1 ht2
  obtain ⟨-, vm⟩ := mulM_spec m fx ft (big20 (hxt.trans (by norm_num)))
  have hm : val (-(ExecFloat.Binary.mul x t m)) = -val (ExecFloat.Binary.mul x t m) := val_neg G7
  have em : |val (-(ExecFloat.Binary.mul x t m)) - -val x * val t| ≤ 1 / 2 ^ 52 * |-val x * val t| + 1 / 2 ^ 200 := by
    rw [hm, show -val (ExecFloat.Binary.mul x t m) - -val x * val t =
      -(val (ExecFloat.Binary.mul x t m) - val x * val t) by ring,
      show -val x * val t = -(val x * val t) by ring, abs_neg, abs_neg, vm]
    exact weakM m _
  have hmb : |val (-(ExecFloat.Binary.mul x t m))| ≤ 2 ^ 19 := by
    have := abs_le_of_sub em
    rw [show -val x * val t = -(val x * val t) by ring, abs_neg] at this
    norm_num at this hxt ⊢; linarith only [this, hxt]
  have hqb : |val q| ≤ 2 ^ 21 := by
    have := abs_le_of_sub eq; norm_num at this bQ ⊢; linarith only [this, bQ]
  obtain ⟨-, vL⟩ := fmaM_val m (neg_fin G7) fq fg (by
    refine (abs_add_le _ _).trans ?_
    have := pm' hmb hqb
    have b : (2 : ℝ) ^ 41 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at this b hgb ⊢; linarith only [this, hgb, b])
  have eL := weakM m (val (-(ExecFloat.Binary.mul x t m)) * val q + val g)
  rw [← vL, ← r2] at eL
  have E := geo_realM (by rw [abs_neg]; exact h1.trans (by norm_num)) bQ et em eq eL
  have hpi := c_spec.2.2.2
  refine ⟨fs, fL, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (bs.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  · exact le_of_mul_le_mul_right (bL.trans_eq (one_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
  · rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    set P := pv (cs.map fun c => val (SL.word c)) Tv
    have e : val s + val L - (Real.pi / 2 - Real.arcsin (val x)) =
        (val L - (-val x * (Tv * P) + val g)) + (val g - gi) +
          (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2) -
          (val x * (c + Tv * P) - Real.arcsin (val x)) := by
      linear_combination i1
    have k1 := abs_sub ((val L - (-val x * (Tv * P) + val g)) + (val g - gi) +
      (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2))
      (val x * (c + Tv * P) - Real.arcsin (val x))
    have k2 := abs_add_le ((val L - (-val x * (Tv * P) + val g)) + (val g - gi))
      (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2)
    have k3 := abs_add_le (val L - (-val x * (Tv * P) + val g)) (val g - gi)
    rw [e]
    linarith only [k1, k2, k3, E, hB', hg, hgb, hpi, abs_nonneg (val L)]

/-! ## The test -/

/-- **The rounding test** in the mode `m`. -/
theorem testM (m : Mode) {s L e : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L) (fe : Fin64 e)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (he1 : |val e| ≤ 1) (hf0 : 1 / 2 ^ 80 ≤ |f|)
    (hE : |val s + val L - f| + 1 / 2 ^ 52 * (|val L| + |val e|) + 1 / 2 ^ 200 ≤ val e)
    (h : ExecFloat.Binary.toNatBits (ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m) =
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.add s (ExecFloat.Binary.add L e m) m)) :
    IsRound m f (ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m) := by
  have a1 := abs_sub (val L) (val e)
  have a2 := abs_add_le (val L) (val e)
  obtain ⟨f1, v1⟩ := subM_spec m fL fe (big20 (a1.trans (by linarith only [hL, he1])))
  obtain ⟨f2, v2⟩ := addM_spec m fL fe (big20 (a2.trans (by linarith only [hL, he1])))
  have e1 := weakM m (val L - val e)
  have e2 := weakM m (val L + val e)
  rw [← v1] at e1
  rw [← v2] at e2
  have b1 := abs_le_of_sub e1
  have b2 := abs_le_of_sub e2
  obtain ⟨g1, w1⟩ := addM_spec m fs f1 (big20 ((abs_add_le _ _).trans (by linarith only [b1, a1, hs, hL, he1])))
  obtain ⟨g2, w2⟩ := addM_spec m fs f2 (big20 ((abs_add_le _ _).trans (by linarith only [b2, a2, hs, hL, he1])))
  have h' : ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m =
      ExecFloat.Binary.add s (ExecFloat.Binary.add L e m) m := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m), h,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have hv := congrArg val h'
  rw [w1, w2] at hv
  obtain ⟨p1, p2⟩ := abs_le.1 e1
  obtain ⟨q1, q2⟩ := abs_le.1 e2
  obtain ⟨n1, n2⟩ := abs_le.1 (le_refl |val s + val L - f|)
  have n0 := abs_nonneg (val s + val L - f)
  have lo1 : val s + val (ExecFloat.Binary.sub L e m) ≤ f := by linarith only [p2, a1, n2, hE]
  have hi1 : f ≤ val s + val (ExecFloat.Binary.add L e m) := by linarith only [q1, a2, n1, hE]
  have fb : |f| ≤ 16 := by
    have := abs_sub (val s + val L) (val s + val L - f)
    rw [sub_sub_cancel] at this
    have k := abs_add_le (val s) (val L)
    linarith only [this, k, hs, hL, hE, he1, le_abs_self (val e), abs_nonneg (val L), abs_nonneg (val e)]
  refine isRound_mid g1 (by rw [w1]; exact (roundAtM_squeeze m lo1 hi1 hv).symm) (le_trans ?_ hf0) (fb.trans ?_)
  · rw [show (1 : ℝ) / 2 ^ 80 = 2 ^ (-80 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Atan.Cell
