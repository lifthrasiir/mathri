/-
`acos` on `x·S(x²)` (`Mathri.Atan.Geo.fn`), `S(w) = arcsin(√w)/√w`, in two sizes, with FMA. With `t`,
`P` and `c_0` those of `asin` (`Mathri.Atan.F64.Geo.Tier`) and `C + Cl` near `π/2`:

* `ops8c`, faithful (`p0`): `p + pl = x·c_0` and `s + e = C - p` exactly,
  `s + fma(-x·t, P, ((e - pl) + Cl))`;
* `ops4c`: `fma(-x, fma(t, P, c_0), C)`.

`rowOKc`, `rowOKr` check the rows, relatively to `arccos x`, which is small near 1; `acos_spec8`,
`acos_spec4` give the whole function, with a slow path for the other inputs. No axiom.
-/
module

public import Mathri.Atan.F64.Geo.Tier
import Mathri.Atan.F64.SpecWord
import Mathri.IR.SL.Exact
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.ArcTiny

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The operations -/

def ops8c : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
  t := fma(x, x, -w);
  t2 := t * t;
  t4 := t2 * t2;
  a := fma(t, c8, c7);
  b := fma(t, c6, c5);
  h := fma(t2, a, b);
  d := fma(t, c4, c3);
  e := fma(t, c2, c1);
  l := fma(t2, d, e);
  q := fma(t4, h, l);
  m := x * t;
  (p, pl) := x * c0;
  (s, se) := 0x3ff921fb54442d18 + -p;
  f := se - pl;
  g := f + 0x3c91a62633145c07;
  r := fma(-m, q, g);
  y := s + r; }

def ops4c : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4] {
  t := fma(x, x, -w);
  t2 := t * t;
  d := fma(t, c4, c3);
  e := fma(t, c2, c1);
  q := fma(t2, d, e);
  r := fma(t, q, c0);
  y := fma(-x, r, 0x3ff921fb54442d18); }

/-- The operations between `t` and the last. -/
def mid8c : List SL.Op := (ops8c.drop 1).take 15
def mid4c : List SL.Op := (ops4c.drop 1).take 5

/-! ## The rows -/

/-- A bound of `|x|` on the cell `p`, times `2^256`: `(1 + x²)/2`. -/
def rowR (A : Anch) (p : ℕ) : ℕ := (2 ^ A.S + (A.C p + A.H p).toNat) * 2 ^ (255 - A.S)

/-- The words of a row pass: `s + L` within `arccos x/D` of `arccos x`. -/
def rowOKc (A : Anch) (mid : List SL.Op) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (rowR A p) 0 T mid ws with
      | some (L :: _ :: _ :: _ :: s :: _) => decide (L.p = 0) && decide (s.p = 0) &&
          Poly.forceN (L.e + rowB A p w cs + 2 ^ 166) fun E =>
            decide (E * D + E + L.m + L.e ≤ s.l)
      | _ => false)
  | _ => false

/-- The words of a row pass: `C - x·r` within `arccos x/D` of `arccos x`. -/
def rowOKr (A : Anch) (mid : List SL.Op) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (rowR A p) 0 T mid ws with
      | some (r :: _) => decide (r.p = 0) &&
          Poly.forceN (r.e + rowB A p w cs + 2 ^ 203) fun E =>
            decide (E * D + E + (rowR A p * (r.m + r.e) / 2 ^ 256 + 1) ≤ 884279719003555 * 2 ^ 207)
      | _ => false)
  | _ => false

/-- The table passes. -/
def TabOKc (A : Anch) (ok : ℕ → List ℕ → Bool) (cs : List Col) : Prop :=
  colsOK A.asn cs = true ∧ ∀ r < nR A.asn, ok (cellOf A.asn r) (rowWs cs r) = true

/-- The two sizes, from their checks by pairs of rows. -/
theorem tabOKc8 {A : Anch} {ok : ℕ → List ℕ → Bool} {T U : List (BitVec 64)}
    (hc : colsOK A.asn (cols8 T U) = true) (h : ∀ j < nR A.asn / 2, pair 8 (onCell A.asn ok) T U j = true) :
    TabOKc A ok (cols8 T U) := ⟨hc, fun r hr => (onCell_eq _ _ _ _).symm.trans (pairs8 h r (hr.trans_eq (nR_two _)))⟩

theorem tabOKc4 {A : Anch} {ok : ℕ → List ℕ → Bool} {T U : List (BitVec 64)}
    (hc : colsOK A.asn (cols4 T U) = true) (h : ∀ j < nR A.asn / 2, pair 4 (onCell A.asn ok) T U j = true) :
    TabOKc A ok (cols4 T U) := ⟨hc, fun r hr => (onCell_eq _ _ _ _).symm.trans (pairs4 h r (hr.trans_eq (nR_two _)))⟩

/-- What a cell gives of `x`. -/
private theorem rowR_ge {A : Anch} (hS : A.S ≤ 64) {p : ℕ} {x : ℝ} (hW : A.In p (x ^ 2)) :
    |x| * 2 ^ 256 ≤ rowR A p := by
  have hp : (0 : ℝ) < 2 ^ A.S := by positivity
  have h1 := (abs_le.1 hW).2
  have h2 : x ^ 2 * 2 ^ A.S ≤ ((A.C p + A.H p).toNat : ℝ) := by
    have h3 : ((A.C p + A.H p : ℤ) : ℝ) ≤ ((A.C p + A.H p).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    refine le_trans ?_ h3
    push_cast
    have h4 : x ^ 2 ≤ ((A.C p : ℝ) + A.H p) / 2 ^ A.S := by rw [add_div]; linarith only [h1]
    rwa [le_div_iff₀ hp] at h4
  have h5 : |x| ≤ (1 + x ^ 2) / 2 := by
    have := sq_nonneg (|x| - 1)
    rw [sub_sq, sq_abs] at this
    linarith only [this]
  have e : (2 : ℝ) ^ (255 - A.S) * 2 ^ A.S = 2 ^ 255 := by rw [← pow_add]; congr 1; omega
  have h6 : (rowR A p : ℝ) = (2 ^ A.S + ((A.C p + A.H p).toNat : ℝ)) * 2 ^ (255 - A.S) := by
    unfold rowR; push_cast; rfl
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ (255 - A.S))
  have h8 : (1 + x ^ 2) * 2 ^ 255 = (2 ^ A.S + x ^ 2 * 2 ^ A.S) * 2 ^ (255 - A.S) := by
    rw [← e]; ring
  have h9 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have h10 : (1 + x ^ 2) / 2 * 2 ^ 256 = (1 + x ^ 2) * 2 ^ 255 := by ring
  rw [h10, h8] at h9
  linarith only [h9, h7]

/-- The kernels end near `arccos x`. -/
def NearS (D : ℕ) (f : ℝ) (y : Binary64) : Prop :=
  ∃ s L : Binary64, y = s + L ∧ Fin64 s ∧ Fin64 L ∧ |val s + val L - f| ≤ 1 / D * f ∧ 0 ≤ f
def NearF (D : ℕ) (f : ℝ) (x y : Binary64) : Prop :=
  ∃ r : Binary64, y = ExecFloat.Binary.fma (-x) r (SL.word 0x3ff921fb54442d18) ∧ Fin64 r ∧
    |val (SL.word 0x3ff921fb54442d18) - val x * val r - f| ≤ 1 / D * f ∧ 1 / 2 ^ 60 ≤ f

private theorem run8c (ws : List ℕ) (x : Binary64) (h : ws.length = 10) :
    SL.run ops8c (ws.reverse.map SL.word ++ [x]) =
      (let l := SL.run mid8c (start ws (ExecFloat.Binary.fma x x (-SL.word (ws.getD 0 0))) x)
       (l.getD 4 (SL.word 0) + l.getD 0 (SL.word 0)) :: l) := by
  match ws, h with
  | [_, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem run4c (ws : List ℕ) (x : Binary64) (h : ws.length = 6) :
    SL.run ops4c (ws.reverse.map SL.word ++ [x]) =
      (let l := SL.run mid4c (start ws (ExecFloat.Binary.fma x x (-SL.word (ws.getD 0 0))) x)
       ExecFloat.Binary.fma (-x) (l.getD 0 (SL.word 0)) (SL.word 0x3ff921fb54442d18) :: l) := by
  match ws, h with
  | [_, _, _, _, _, _], _ => rfl

private theorem ideal8c (w : ℕ) (ws : List ℕ) (x t : Binary64) (T : ℝ) (h : ws.length = 9) :
    let Is := SL.irun mid8c (start (w :: ws) t x) (startI (w :: ws) T (val x))
    let s := (SL.run mid8c (start (w :: ws) t x)).getD 4 (SL.word 0)
    Is.getD 4 0 = val s ∧ val s + Is.getD 0 0 = val (SL.word 0x3ff921fb54442d18) +
      val (SL.word 0x3c91a62633145c07) - val x * pv (ws.map fun c => val (SL.word c)) T := by
  match ws, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_⟩
    simp only [mid8c, ops8c, start, startI, List.drop, List.take, SL.irun, SL.run, SL.Op.ideal, SL.Arg.ideal,
      SL.Op.eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
    ring

private theorem ideal4c (w : ℕ) (ws : List ℕ) (x t : Binary64) (T : ℝ) (h : ws.length = 5) :
    (SL.irun mid4c (start (w :: ws) t x) (startI (w :: ws) T (val x))).getD 0 0 =
      pv (ws.map fun c => val (SL.word c)) T := by
  match ws, h with
  | [_, _, _, _, _], _ =>
    simp only [mid4c, ops4c, start, startI, List.drop, List.take, SL.irun, SL.Op.ideal, SL.Arg.ideal,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
    ring

/-- The row an input of the fast path reads, and what holds there. -/
private theorem row_facts {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {ok : ℕ → List ℕ → Bool} {cs : List Col} (hT : TabOKc A ok cs)
    (hok : ∀ p w ws, ok p (w :: ws) = true → wsOK A w ws = true) (hl : 1 ≤ cs.length)
    {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax true) :
    ∃ p w ws, (w :: ws).length = cs.length ∧ ok p (w :: ws) = true ∧
      inputs true cs x = (w :: ws).reverse.map SL.word ++ [x] ∧
      |val x| * 2 ^ 256 ≤ rowR A p ∧
      (let t := ExecFloat.Binary.fma x x (-SL.word w)
       let T := val x ^ 2 - val (SL.word w)
       Fin64 t ∧ |val t - T| ≤ u * |T| + η ∧ |T| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
         |val x * pv (ws.map fun c => val (SL.word c)) T - Real.arcsin (val x)| * 2 ^ 256 ≤
           rowB A p w ws * |val x|) := by
  obtain ⟨p, hp, hW, hr⟩ := red_spec hS fx (by rw [ha]; exact hx)
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn (hS.N ▸ hp)
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  have hlen : (rowWs cs (rowOf A.asn p)).length = cs.length := by simp [rowWs]
  have hi := inputs_eq hT.1 hr
  rw [ha] at hi hrow hlen
  generalize rowWs cs (rowOf true p) = ws at hrow hlen hi
  match ws, hlen, hrow, hi with
  | [], h, _, _ => simp at h; omega
  | w :: cw, hlen, hrow, hi =>
    have hws := hok _ _ _ hrow
    obtain ⟨⟨fw, hwb⟩, -, a1, a2⟩ := ws_spec hA hS.le hp hws hW
    have hx1 : val x ^ 2 ≤ 65536 := hx.trans (by simp only [xMax, ↓reduceIte]; norm_num)
    obtain ⟨ft, et⟩ := red_t fx hx1 fw hwb
    have hS64 : A.S ≤ 64 := by
      simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at hws; exact hws.1.1.1
    refine ⟨p, w, cw, hlen, hrow, hi, rowR_ge hS64 hW, ft, et, a1, ?_⟩
    rw [ha] at a2
    exact a2

private theorem c_spec : Fin64 (SL.word 0x3ff921fb54442d18) ∧
    val (SL.word 0x3ff921fb54442d18) = 884279719003555 / 2 ^ 49 ∧
    |val (SL.word 0x3ff921fb54442d18) - Real.pi / 2| ≤ 1 / 2 ^ 53 ∧
    |val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2| ≤ 1 / 2 ^ 90 :=
  ⟨sp64_PI2h.1, sp64_PI2h.2, sp64_pi2.2, sp64_pi2.1⟩

/-- **The faithful kernel.** -/
theorem ker8c {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 0 < D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOKc A mid8c D) cs)
    {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (hx : val x ^ 2 ≤ xMax true) : NearS D (Real.arccos (val x)) (ker true cs ops8c x) := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hR, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w ws h => by simp only [rowOKc, Bool.and_eq_true] at h; exact h.1) (by omega) fx hx
  have hl9 : ws.length = 9 := by simp at hlen; omega
  unfold ker
  rw [hi, run8c _ _ (by simp [hl9])]
  simp only [List.getD_cons_zero]
  simp only [rowOKc, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i L _ _ _ s rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨pL, ps⟩, hE⟩ := hrow
  have G := runAV_good hrun fx ft (by simpa using h1) (by simpa using h0) (by simpa using hR) a1 et
  obtain ⟨fL, HL⟩ := goods_at G (i := 0) rfl
  obtain ⟨fs, Hs⟩ := goods_at G (i := 4) rfl
  obtain ⟨i1, i2⟩ := ideal8c w ws x (ExecFloat.Binary.fma x x (-SL.word w)) (val x ^ 2 - val (SL.word w)) hl9
  rw [i1] at Hs
  have e1 := HL.e
  have m1 := HL.m
  have l1 := Hs.l
  rw [pL, pow_zero, mul_one, SL.S_eq] at e1 m1
  rw [ps, pow_zero, mul_one, SL.S_eq] at l1
  set Lv := (SL.run mid8c (start (w :: ws) (ExecFloat.Binary.fma x x (-SL.word w)) x)).getD 0 (SL.word 0)
  set sv := (SL.run mid8c (start (w :: ws) (ExecFloat.Binary.fma x x (-SL.word w)) x)).getD 4 (SL.word 0)
  set Li := (SL.irun mid8c (start (w :: ws) (ExecFloat.Binary.fma x x (-SL.word w)) x)
    (startI (w :: ws) (val x ^ 2 - val (SL.word w)) (val x))).getD 0 0
  set P := pv (ws.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  have hE' : ((L.e : ℝ) + rowB A p w ws + 2 ^ 166) * D + (L.e + rowB A p w ws + 2 ^ 166) + L.m + L.e ≤ s.l := by
    exact_mod_cast hE
  have a3 : |val x * P - Real.arcsin (val x)| * 2 ^ 256 ≤ rowB A p w ws :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  have c4 := c_spec.2.2.2
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  have hf0 := Real.arccos_nonneg (val x)
  set f := Real.arccos (val x)
  have k : |val sv + val Lv - f| * 2 ^ 256 ≤ L.e + rowB A p w ws + 2 ^ 166 := by
    have e : val sv + val Lv - f = (val Lv - Li) + -(val x * P - Real.arcsin (val x)) +
        (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2) := by
      rw [hf]; linear_combination i2
    have t1 := abs_add_le (val Lv - Li + -(val x * P - Real.arcsin (val x)))
      (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2)
    have t2 := abs_add_le (val Lv - Li) (-(val x * P - Real.arcsin (val x)))
    rw [abs_neg] at t2
    rw [← e] at t1
    have c5 := mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at c5 e1 a3 ⊢
    linarith only [t1, t2, c5, e1, a3]
  refine ⟨sv, Lv, rfl, fs, fL, ?_, hf0⟩
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have t3 : |val sv| ≤ |val sv + val Lv - f| + |val Lv - Li| + |Li| + f := by
    have q1 := abs_add_le (val sv + val Lv - f) (f - val Lv)
    have q2 := abs_sub f (val Lv)
    have q3 := abs_add_le (val Lv - Li) Li
    rw [show val sv + val Lv - f + (f - val Lv) = val sv by ring] at q1
    rw [sub_add_cancel] at q3
    rw [abs_of_nonneg hf0] at q2
    linarith only [q1, q2, q3]
  have t4 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hD']
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  have t5 := mul_le_mul_of_nonneg_right k hD'.le
  linarith only [t4, t5, k, hE', l1, m1, e1]

/-- **The kernel of the lower tiers.** -/
theorem ker4c {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 0 < D) {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOKr A mid4c D) cs)
    {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (hx : val x ^ 2 ≤ xMax true) : NearF D (Real.arccos (val x)) x (ker true cs ops4c x) := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hR, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w ws h => by simp only [rowOKr, Bool.and_eq_true] at h; exact h.1) (by omega) fx hx
  have hl5 : ws.length = 5 := by simp at hlen; omega
  unfold ker
  rw [hi, run4c _ _ (by simp [hl5])]
  simp only [List.getD_cons_zero]
  simp only [rowOKr, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i r rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨pr, hE⟩ := hrow
  have G := runAV_good hrun fx ft (by simpa using h1) (by simpa using h0) (by simpa using hR) a1 et
  obtain ⟨fr, Hr⟩ := goods_at G (i := 0) rfl
  rw [ideal4c _ _ _ _ _ hl5] at Hr
  have e1 := Hr.e
  have m1 := Hr.val_le
  rw [pr, pow_zero, mul_one, SL.S_eq] at e1 m1
  set rv := (SL.run mid4c (start (w :: ws) (ExecFloat.Binary.fma x x (-SL.word w)) x)).getD 0 (SL.word 0)
  set P := pv (ws.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  have a3 : |val x * P - Real.arcsin (val x)| * 2 ^ 256 ≤ rowB A p w ws :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  obtain ⟨-, vc, c4, -⟩ := c_spec
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  have hf0 := Real.arccos_nonneg (val x)
  set f := Real.arccos (val x)
  set C := val (SL.word 0x3ff921fb54442d18) with hC
  have k : |C - val x * val rv - f| * 2 ^ 256 ≤ r.e + rowB A p w ws + 2 ^ 203 := by
    have e : C - val x * val rv - f = -(val x * (val rv - P)) + -(val x * P - Real.arcsin (val x)) +
        (C - Real.pi / 2) := by rw [hf]; ring
    have t1 := abs_add_le (-(val x * (val rv - P)) + -(val x * P - Real.arcsin (val x))) (C - Real.pi / 2)
    have t2 := abs_add_le (-(val x * (val rv - P))) (-(val x * P - Real.arcsin (val x)))
    rw [abs_neg, abs_neg, abs_mul] at t2
    rw [← e] at t1
    have t6 := mul_le_of_le_one_left (abs_nonneg (val rv - P)) h1
    have c5 := mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at c5 e1 a3 ⊢
    linarith only [t1, t2, c5, e1, a3, t6]
  have hq : |val x| * |val rv| * 2 ^ 256 ≤ ((rowR A p * (r.m + r.e) / 2 ^ 256 + 1 : ℕ) : ℝ) := by
    have h3 := (Nat.lt_div_mul_add (a := rowR A p * (r.m + r.e)) (Nat.two_pow_pos 256)).le
    have h4 : ((rowR A p * (r.m + r.e) : ℕ) : ℝ) ≤
        ((rowR A p * (r.m + r.e) / 2 ^ 256 + 1 : ℕ) : ℝ) * 2 ^ 256 := by
      exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact h3 : rowR A p * (r.m + r.e) ≤
        (rowR A p * (r.m + r.e) / 2 ^ 256 + 1) * 2 ^ 256)
    have h5 := mul_le_mul hR m1 (by positivity) (Nat.cast_nonneg _)
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h5.trans (le_trans (le_of_eq ?_) h4)))
      (by positivity : (0 : ℝ) < 2 ^ 256)
    · ring
    · push_cast; ring
  have hE' : ((r.e : ℝ) + rowB A p w ws + 2 ^ 203) * D + (r.e + rowB A p w ws + 2 ^ 203) +
      ((rowR A p * (r.m + r.e) / 2 ^ 256 + 1 : ℕ) : ℝ) ≤ C * 2 ^ 256 := by
    have : C * 2 ^ 256 = ((884279719003555 * 2 ^ 207 : ℕ) : ℝ) := by rw [vc]; push_cast; ring
    rw [this]; exact_mod_cast hE
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- `arccos x` is not small
  have t3 : C ≤ |C - val x * val rv - f| + |val x| * |val rv| + f := by
    have q1 := le_abs_self (C - val x * val rv - f)
    have q2 := le_abs_self (val x * val rv)
    rw [abs_mul] at q2
    linarith only [q1, q2]
  have t4 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have key : ((r.e : ℝ) + rowB A p w ws + 2 ^ 203) * D ≤ f * 2 ^ 256 := by
    linarith only [t4, hE', hq, k]
  refine ⟨rv, rfl, fr, ?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hD']
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    have t5 := mul_le_mul_of_nonneg_right k hD'.le
    linarith only [t5, key]
  · have b0 : (0 : ℝ) ≤ (r.e : ℝ) + rowB A p w ws := by positivity
    have q := mul_le_mul_of_nonneg_left hD1 (by positivity : (0 : ℝ) ≤ (r.e : ℝ) + rowB A p w ws + 2 ^ 203)
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at q key b0 ⊢
    linarith only [q, key, b0]

/-! ## The last rounding -/

private theorem f_le (x : ℝ) : Real.arccos x ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four

private theorem big4 : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
  calc (8 : ℝ) = 2 ^ (3 : ℤ) := by norm_num
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem NearS.faithful {D : ℕ} (hD : 2 ^ 54 ≤ D) {f : ℝ} {y : Binary64} (h : NearS D f y) (hf : f ≤ 4) :
    Fin64 y ∧ |val y - f| ≤ ulp f := by
  obtain ⟨s, L, rfl, fs, fL, h1, h0⟩ := h
  have hD0 : (2 ^ 54 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / 2 ^ 54 := one_div_le_one_div_of_le (by positivity) hD0
  have k := h1.trans (mul_le_mul_of_nonneg_right hD1 h0)
  have ff : Fin64 (s + L) := add_fin fs fL (by
    have := abs_sub_abs_le_abs_sub (val s + val L) f
    rw [abs_of_nonneg h0] at this
    linarith only [this, k, hf, h0, big4])
  refine ⟨ff, ?_⟩
  rw [add_val ff]
  refine Mathri.F64.faithful (k.trans ?_)
  have g := ulp_ge f
  rw [abs_of_nonneg h0, zpow_neg] at g
  norm_num at g ⊢
  linarith only [g]

theorem NearF.within {D : ℕ} (hD : 0 < D) {p : ℕ} (hp : 2 ^ 53 / (D : ℝ) + 3 ≤ 2 ^ p) {f : ℝ}
    {x y : Binary64} (h : NearF D f x y) (fx : Fin64 x) (hf : f ≤ 4) :
    Fin64 y ∧ |val y - f| ≤ 2 ^ (p : ℤ) * ulp f := by
  obtain ⟨r, rfl, fr, h1, h0⟩ := h
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) h0
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hd : 1 / (D : ℝ) ≤ 1 := (div_le_one (by linarith only [hD1])).2 hD1
  have k := h1.trans (mul_le_of_le_one_left hf0.le hd)
  obtain ⟨fc, -, -, -⟩ := c_spec
  have e : val (-x) * val r + val (SL.word 0x3ff921fb54442d18) =
      val (SL.word 0x3ff921fb54442d18) - val x * val r := by rw [val_neg fx]; ring
  have hV := abs_sub_abs_le_abs_sub (val (SL.word 0x3ff921fb54442d18) - val x * val r) f
  rw [abs_of_nonneg hf0.le] at hV
  have ff : Fin64 (ExecFloat.Binary.fma (-x) r (SL.word 0x3ff921fb54442d18)) :=
    fma_fin (neg_fin fx) fr fc (by rw [e]; linarith only [hV, k, hf, big4])
  refine ⟨ff, ?_⟩
  rw [fma_val ff, e]
  set V := val (SL.word 0x3ff921fb54442d18) - val x * val r
  have er := roundAt_err V
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 160 := by unfold η; norm_num
  rw [hu] at er
  have g := ulp_ge f
  rw [abs_of_nonneg hf0.le, zpow_neg, show ((2 : ℝ) ^ (53 : ℤ))⁻¹ = 1 / 2 ^ 53 by norm_num] at g
  have k2 := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 * f)
  have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have e3 : (2 ^ 53 / (D : ℝ) + 3) * (1 / 2 ^ 53 * f) = 1 / D * f + 3 / 2 ^ 53 * f := by field_simp
  rw [e3] at k2
  rw [zpow_natCast]
  have t := abs_add_le (Model.roundAt fmt V - V) (V - f)
  rw [sub_add_sub_cancel] at t
  linarith only [t, er, h1, k2, k3, hV, k, hη, h0]

/-! ## The function -/

/-- `2^-55`. -/
def wLoC : BitVec 64 := 0x3c80000000000000#64

/-- `arccos x` rounds to `RN(π/2)` for a small `x`. -/
private theorem tiny_acos {slow : Fn1D} (hs : AcosSpec64 slow.run 0) :
    AcosSpec64 (outF wLoC (.f64 0x3ff921fb54442d18) slow) 0 := by
  obtain ⟨s1, s2⟩ := hs
  have ho := fun x => outF_eq (lo := wLoC) (by decide) (by decide) (.f64 0x3ff921fb54442d18) slow x
  have wa : wordAbs wLoC.toNat = 1 / 2 ^ 55 := by
    change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num
  refine ⟨fun x fx hx1 => ?_, fun x hx => ?_⟩
  · rcases ho x with ⟨-, h, e⟩ | e
    · rw [wa] at h
      rw [e]
      obtain ⟨fc, -, c1, -⟩ := c_spec
      refine ⟨fc, ?_⟩
      change |val (SL.word 0x3ff921fb54442d18) - _| ≤ _
      have a := Mathri.Real.arcsin_sub_le (t := val x) (h.trans (by norm_num))
      have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
      have h4 : |val x| ^ 3 ≤ |val x| := by
        calc |val x| ^ 3 ≤ |val x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg _) hx1 (by norm_num)
          _ = _ := pow_one _
      have g := ulp_ge_pow (E := 0) (v := Real.arccos (val x)) (by
        rw [zpow_zero, abs_of_nonneg (Real.arccos_nonneg _), hf]
        have := (abs_le.1 a).2
        have := Real.pi_gt_three
        have := le_abs_self (val x)
        norm_num at h
        linarith only [‹Real.arcsin (val x) - val x ≤ _›, h4, ‹3 < Real.pi›, ‹val x ≤ |val x|›, h])
      have t1 := abs_add_le (val (SL.word 0x3ff921fb54442d18) - Real.pi / 2)
        (Real.arcsin (val x) - val x + val x)
      have t2 := abs_add_le (Real.arcsin (val x) - val x) (val x)
      rw [zpow_zero, one_mul, hf]
      rw [hf] at g
      rw [show val (SL.word 0x3ff921fb54442d18) - (Real.pi / 2 - Real.arcsin (val x)) =
        val (SL.word 0x3ff921fb54442d18) - Real.pi / 2 + (Real.arcsin (val x) - val x + val x) by ring]
      norm_num at g h c1
      linarith only [t1, t2, a, h, h4, c1, g]
    · rw [e]; exact s1 x fx hx1
  · rw [(ho x).resolve_left fun h => hx ⟨h.1, by
      have := h.2.1; rw [wa] at this; norm_num at this; linarith only [this]⟩]
    exact s2 x hx

/-- The whole function around a kernel. -/
private theorem acos_shell {cs : List Col} {os : List SL.Op} {p : ℤ} (hp : 0 ≤ p)
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → 1 / 2 ^ 60 ≤ |val x| → val x ^ 2 ≤ xMax true →
      Fin64 (ker true cs os x) ∧
        |val (ker true cs os x) - Real.arccos (val x)| ≤ 2 ^ p * ulp (Real.arccos (val x)))
    {slow : Fn1D} (hs : AcosSpec64 slow.run 0) (cold name : String) :
    AcosSpec64 (fn wLoC wHiS true cs os (.f64 0x3ff921fb54442d18) slow cold name).run p := by
  obtain ⟨s1, s2⟩ := tiny_acos hs
  have hHi : wordAbs wHiS.toNat = 16351 / 16384 := by
    change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num
  have sh := fun x => quickShell_ge (lo := wLoC) (hi := wHiS) (Lo := 1 / 2 ^ 55) (Hi := 16351 / 16384)
    (by decide) (by decide) (by decide)
    (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) hHi (ker true cs os) (outF wLoC (.f64 0x3ff921fb54442d18) slow) x
  have hr := fun x => fn_run wLoC wHiS true cs os (.f64 0x3ff921fb54442d18) slow cold name x
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩
  · rw [hr]
    rcases sh x with ⟨-, h1, h2, e⟩ | e
    · rw [e]
      refine hk x fx (h2.le.trans (by norm_num)) (le_trans (by norm_num) h1) ?_
      simp only [xMax, ↓reduceIte]
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h2.le
      rw [← sq] at this; norm_num at this ⊢; linarith only [this]
    · rw [e]
      refine ⟨(s1 x fx h1).1, (s1 x fx h1).2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
        ((two_zpow_pos _).le.trans (ulp64_ge_min _))
  · rw [hr, (sh x).resolve_left fun h => hx ⟨h.1, h.2.2.1.le.trans (by norm_num)⟩]
    exact s2 x hx

/-- **`acos_p0`.** -/
theorem acos_spec8 {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 2 ^ 54 ≤ D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOKc A mid8c D) cs)
    {slow : Fn1D} (hs : AcosSpec64 slow.run 0) (cold name : String) :
    AcosSpec64 (fn wLoC wHiS true cs ops8c (.f64 0x3ff921fb54442d18) slow cold name).run 0 :=
  acos_shell le_rfl (fun x fx h1 h0 hx => by
    rw [zpow_zero, one_mul]
    exact (ker8c hS ha hA (lt_of_lt_of_le (by norm_num) hD) hl hT fx h1 h0 hx).faithful hD (f_le _)) hs _ _

/-- **The lower tiers of `acos`.** -/
theorem acos_spec4 {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D p : ℕ}
    (hD : 0 < D) (hp : 2 ^ 53 / (D : ℝ) + 3 ≤ 2 ^ p) {cs : List Col} (hl : cs.length = 6)
    (hT : TabOKc A (rowOKr A mid4c D) cs) {slow : Fn1D} (hs : AcosSpec64 slow.run 0) (cold name : String) :
    AcosSpec64 (fn wLoC wHiS true cs ops4c (.f64 0x3ff921fb54442d18) slow cold name).run p :=
  acos_shell (by positivity) (fun x fx h1 h0 hx =>
    (ker4c hS ha hA hD hl hT fx h1 h0 hx).within hD hp fx (f_le _)) hs _ _

end Mathri.Atan.Geo
