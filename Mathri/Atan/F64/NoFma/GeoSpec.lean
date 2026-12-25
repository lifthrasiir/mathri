/-
`atan`, `asin` and `acos` on `x·S(x²)` without FMA (`Mathri.Atan.Geo.fnN`), on the tables of the programs
with FMA:

* `ops8n`, `ops8nc` (`asin`, `acos`, faithful): `t` and `x·c_0` from the halves of `x`
  (`Mathri.Atan.Geo.t_split`), the last addition of a large and a small term;
* `ops4n`, `ops4nc` (the lower tiers): the operations as they stand.

The checks are those with FMA (`Mathri.Atan.F64.Geo.Check`), with the larger errors of `t` and of the halves
of `x·c_0` as starting bounds of `Mathri.IR.SL.absRun`. No axiom.
-/
module

public import Mathri.Atan.F64.NoFma.GeoRed
public import Mathri.Atan.F64.Geo.Acos
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Err
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The operations -/

def ops8n : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
  xl := x - xh;
  sx := x + xh;
  a := xh * xh;
  b := a - w;
  c := xl * sx;
  t := b + c;
  p := xh * c0;
  pl := xl * c0;
  t2 := t * t;
  t4 := t2 * t2;
  a1 := t * c8;
  a2 := a1 + c7;
  b1 := t * c6;
  b2 := b1 + c5;
  h1 := t2 * a2;
  h := h1 + b2;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  f := pl + r;
  y := p + f; }

def ops8nc : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
  xl := x - xh;
  sx := x + xh;
  a := xh * xh;
  b := a - w;
  c := xl * sx;
  t := b + c;
  p := xh * c0;
  pl := xl * c0;
  t2 := t * t;
  t4 := t2 * t2;
  a1 := t * c8;
  a2 := a1 + c7;
  b1 := t * c6;
  b2 := b1 + c5;
  h1 := t2 * a2;
  h := h1 + b2;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  (s, se) := 0x3ff921fb54442d18 + -p;
  g := 0x3c91a62633145c07 - r;
  g1 := se - pl;
  f := g1 + g;
  y := s + f; }

/-- The operations of `ops8n` after `t`, `p` and `pl`, but the last. -/
def mid8n : List SL.Op := sl% [x, p, pl, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, t] {
  t2 := t * t;
  t4 := t2 * t2;
  a1 := t * c8;
  a2 := a1 + c7;
  b1 := t * c6;
  b2 := b1 + c5;
  h1 := t2 * a2;
  h := h1 + b2;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  f := pl + r; }

def mid8nc : List SL.Op := sl% [x, p, pl, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, t] {
  t2 := t * t;
  t4 := t2 * t2;
  a1 := t * c8;
  a2 := a1 + c7;
  b1 := t * c6;
  b2 := b1 + c5;
  h1 := t2 * a2;
  h := h1 + b2;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  (s, se) := 0x3ff921fb54442d18 + -p;
  g := 0x3c91a62633145c07 - r;
  g1 := se - pl;
  f := g1 + g; }

def ops4n : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4] {
  a := x * x;
  t := a - w;
  t2 := t * t;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  q1 := t2 * d;
  q := q1 + e;
  m := x * t;
  r := m * q;
  p := x * c0;
  y := p + r; }

def ops4nc : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4] {
  a := x * x;
  t := a - w;
  t2 := t * t;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  q1 := t2 * d;
  q := q1 + e;
  r1 := t * q;
  r := c0 + r1;
  z := x * r;
  y := 0x3ff921fb54442d18 - z; }

/-- The operations of `ops4n` after `t`. -/
def mid4n : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, t] {
  t2 := t * t;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  q1 := t2 * d;
  q := q1 + e;
  m := x * t;
  r := m * q;
  p := x * c0;
  y := p + r; }

def mid4nc : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, t] {
  t2 := t * t;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  q1 := t2 * d;
  q := q1 + e;
  r1 := t * q;
  r := c0 + r1;
  z := x * r;
  y := 0x3ff921fb54442d18 - z; }

/-! ## The bounds the analysis starts from -/

/-- `t` within `E·2^-256` of `T`. -/
def avTE (T E : ℕ) : SL.AV := { m := T, l := 0, e := E, p := 0, g := 1074 }

/-- `mid` on `t`, the row `ws` and the values `zs` before it. -/
def runN (R k T E : ℕ) (zs : List SL.AV) (mid : List SL.Op) (ws : List ℕ) : Option (List SL.AV) :=
  (avWs ws.reverse).bind fun as => Row.forceAVs (avTE T E :: (as ++ (zs ++ [avX k]))) (Row.absRunF (cfgR R) mid)

/-- What the operations start from. -/
def startN (ws : List ℕ) (t : Binary64) (zs : List Binary64) (x : Binary64) : List Binary64 :=
  t :: (ws.reverse.map SL.word ++ (zs ++ [x]))
noncomputable def startNI (ws : List ℕ) (t : ℝ) (zs : List ℝ) (x : ℝ) : List ℝ :=
  t :: ((ws.reverse.map fun w => val (SL.word w)) ++ (zs ++ [x]))

private theorem goods_ws2 {ρ : ℝ} {bs : List SL.AV} {ys : List Binary64} {Ys : List ℝ}
    (hx : SL.Goods ρ bs ys Ys) : ∀ {ws : List ℕ} {as : List SL.AV}, avWs ws = some as →
      SL.Goods ρ (as ++ bs) (ws.map SL.word ++ ys) (ws.map (fun w => val (SL.word w)) ++ Ys)
  | [], as, h => by
    obtain rfl := Option.some.inj h; exact hx
  | w :: ws, as, h => by
    simp only [avWs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, bs, hb, rfl⟩ := h
    exact ⟨SL.cst_good w ha, goods_ws2 hx hb⟩

theorem runN_good {R k T E : ℕ} {zs : List SL.AV} {mid : List SL.Op} {ws : List ℕ} {as : List SL.AV}
    (h : runN R k T E zs mid ws = some as) {x t : Binary64} (fx : Fin64 x) (ft : Fin64 t)
    (hx1 : |val x| ≤ 2 ^ k) (hx0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k)
    (hR : |val x| / 2 ^ k * 2 ^ 256 ≤ R) {τ : ℝ} (hτ : |τ| * 2 ^ 256 ≤ T) (ht : |val t - τ| * 2 ^ 256 ≤ E)
    {zv : List Binary64} {zi : List ℝ}
    (hz : ∀ {b : SL.AV} {y : Binary64} {Y : ℝ}, b.Good (|val x| / 2 ^ k) y Y →
      SL.Goods (|val x| / 2 ^ k) (zs ++ [b]) (zv ++ [y]) (zi ++ [Y])) :
    SL.Goods (|val x| / 2 ^ k) as (SL.run mid (startN ws t zv x))
      (SL.irun mid (startN ws t zv x) (startNI ws τ zi (val x))) := by
  simp only [runN, Row.forceAVs_eq, Row.absRunF_eq, Option.bind_eq_some_iff] at h
  obtain ⟨bs, hb, h⟩ := h
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hSe := SL.S_eq
  have hX : (avX k).Good (|val x| / 2 ^ k) x (val x) := by
    refine ⟨fx, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avX])⟩⟩
    · simp only [avX, pow_one]; rw [hSe]; push_cast; rw [pow_add]
      exact le_of_eq (by field_simp)
    · simp only [avX, pow_one]; rw [hSe]; push_cast; rw [pow_add]
      exact le_of_eq (by field_simp)
    · simp [avX]
  have hT : (avTE T E).Good (|val x| / 2 ^ k) t τ := by
    refine ⟨ft, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avTE])⟩⟩
    · simp only [avTE, pow_zero, mul_one]; rw [hSe]; exact hτ
    · simp only [avTE, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
    · simp only [avTE, pow_zero, mul_one]; rw [hSe]; exact ht
  have ok : (cfgR R).Ok (|val x| / 2 ^ k) := by
    refine ⟨by positivity, (div_le_one hk).2 hx1, by rw [hSe]; exact hR, .inr ?_⟩
    simp only [cfgR]
    have := mul_le_mul_of_nonneg_right hx0 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    norm_num at this ⊢; exact this
  have hG := goods_ws2 (hz hX) hb
  have hG' : SL.Goods (|val x| / 2 ^ k) (avTE T E :: (bs ++ (zs ++ [avX k]))) (startN ws t zv x)
      (startNI ws τ zi (val x)) := ⟨hT, hG⟩
  exact SL.absRun_good ok mid hG' h

/-! ## The rows -/

/-- The error of `t = x·x - w`, times `2^256`. -/
def eT (T w : ℕ) : ℕ := ((num 64 w).natAbs * 2 ^ 192 + 3 * T) >>> 53 + 2 ^ 177

/-- The error of `t` from the halves of `x`. -/
def eTs (T : ℕ) : ℕ := (3 * T) >>> 53 + 2 ^ 183

/-- `xh·c_0`, exact, and `(x - xh)·c_0`; the word is `num 256 c_0`. -/
def avP (c : ℕ) : List SL.AV :=
  [{ m := c >>> 25 + 1, l := 0, e := c >>> 77 + 1, p := 1, g := 1074 }, { m := c, l := 0, e := 0, p := 1, g := 1074 }]

/-- `c_0` is a number of 26 bits, between `1/2` and `2`. -/
def c0OK (c0 : ℕ) : Bool :=
  decide (c0 % 2 ^ 27 = 0) && decide (2 ^ 255 ≤ num 256 c0) && decide (num 256 c0 ≤ 2 ^ 257)

/-- `xh`. -/
def avH (k : ℕ) : SL.AV := { m := 2 ^ (256 + k), l := 0, e := 0, p := 1, g := 1074 }

/-- `asin_p0`: `x·c_0 + L` within `x·c_0/D`. -/
def rowOK8n (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (2 ^ 256) 0 T (eTs T) (avP (num 256 c0).toNat) mid8n ws with
      | some (L :: _) => decide (L.p = 1) && decide (((L.e : ℤ) + rowB A p w (c0 :: cs)) * D ≤ num 256 c0) &&
          decide (((L.m : ℤ) + L.e) * 16 ≤ num 256 c0)
      | _ => false)
  | _ => false

/-- `acos_p0`: `s + L` within `arccos x/D`. -/
def rowOK8nc (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (rowR A p) 0 T (eTs T) (avP (num 256 c0).toNat) mid8nc ws with
      | some (L :: _ :: _ :: _ :: s :: _) => decide (L.p = 0) && decide (s.p = 0) &&
          Poly.forceN (L.e + rowB A p w (c0 :: cs) + 2 ^ 166) fun E =>
            decide (E * D + E + L.m + L.e ≤ s.l)
      | _ => false)
  | _ => false

/-- The lower tiers of `atan` and `asin`: `y` within `f/D`. -/
def rowOK4n (A : Anch) (k D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (2 ^ 256) k T (eT T w) [avH k] mid4n ws with
      | some (y :: _) => decide (y.p = 1) && decide ((y.e + rowB A p w cs * 2 ^ k) * (D + 1) ≤ y.l)
      | _ => false)
  | _ => false

/-- The lower tier of `acos`. -/
def rowOK4nc (A : Anch) (D p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: cs => wsOK A w cs &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (rowR A p) 0 T (eT T w) [avH 0] mid4nc ws with
      | some (y :: _) => decide (y.p = 0) && decide ((y.e + rowB A p w cs + 2 ^ 203) * (D + 1) ≤ y.l)
      | _ => false)
  | _ => false

/-! ## What the operations are -/

private theorem run8n (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 8) :
    let c := SL.word c0
    let l := SL.run mid8n (startN (w :: c0 :: cs) ((xh * xh - SL.word w) + (x - xh) * (x + xh)) [(x - xh) * c, xh * c] x)
    (SL.run ops8n ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      xh * c + l.getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [ops8n, mid8n, startN, SL.run, SL.Op.eval, SL.Arg.get, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

private theorem run8nc (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 8) :
    let c := SL.word c0
    let l := SL.run mid8nc (startN (w :: c0 :: cs) ((xh * xh - SL.word w) + (x - xh) * (x + xh)) [(x - xh) * c, xh * c] x)
    (SL.run ops8nc ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      l.getD 4 (SL.word 0) + l.getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    simp only [ops8nc, mid8nc, startN, SL.run, SL.Op.eval, SL.Arg.get, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

private theorem run4n (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 4) :
    (SL.run ops4n ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      (SL.run mid4n (startN (w :: c0 :: cs) (x * x - SL.word w) [xh] x)).getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _], _ => rfl

private theorem run4nc (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 4) :
    (SL.run ops4nc ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])).getD 0 (SL.word 0) =
      (SL.run mid4nc (startN (w :: c0 :: cs) (x * x - SL.word w) [xh] x)).getD 0 (SL.word 0) := by
  match cs, h with
  | [_, _, _, _], _ => rfl

/-- The ideals, as polynomials. -/
local macro "idealN " m:ident : tactic => `(tactic| (
  simp only [$m:ident, startN, startNI, SL.irun, SL.run, SL.Op.ideal, SL.Arg.ideal, SL.Op.eval, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, pv]
  ring))

private theorem ideal8n (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ) (h : cs.length = 8) :
    (SL.irun mid8n (startN (w :: c0 :: cs) t [pl, p] x) (startNI (w :: c0 :: cs) T [Pl, val p] (val x))).getD 0 0 =
      Pl + val x * (T * pv (cs.map fun c => val (SL.word c)) T) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ => idealN mid8n

private theorem ideal8nc (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ) (h : cs.length = 8) :
    let Is := SL.irun mid8nc (startN (w :: c0 :: cs) t [pl, p] x) (startNI (w :: c0 :: cs) T [Pl, val p] (val x))
    let s := (SL.run mid8nc (startN (w :: c0 :: cs) t [pl, p] x)).getD 4 (SL.word 0)
    Is.getD 4 0 = val s ∧ val s + Is.getD 0 0 = val (SL.word 0x3ff921fb54442d18) +
      val (SL.word 0x3c91a62633145c07) - (val p + Pl + val x * (T * pv (cs.map fun c => val (SL.word c)) T)) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_⟩
    idealN mid8nc

private theorem ideal4n (w c0 : ℕ) (cs : List ℕ) (x t xh : Binary64) (T : ℝ) (h : cs.length = 4) :
    (SL.irun mid4n (startN (w :: c0 :: cs) t [xh] x) (startNI (w :: c0 :: cs) T [val xh] (val x))).getD 0 0 =
      val x * pv ((c0 :: cs).map fun c => val (SL.word c)) T := by
  match cs, h with
  | [_, _, _, _], _ => idealN mid4n

private theorem ideal4nc (w c0 : ℕ) (cs : List ℕ) (x t xh : Binary64) (T : ℝ) (h : cs.length = 4) :
    (SL.irun mid4nc (startN (w :: c0 :: cs) t [xh] x) (startNI (w :: c0 :: cs) T [val xh] (val x))).getD 0 0 =
      val (SL.word 0x3ff921fb54442d18) - val x * pv ((c0 :: cs).map fun c => val (SL.word c)) T := by
  match cs, h with
  | [_, _, _, _], _ => idealN mid4nc

/-! ## The kernels -/

/-- The row an input of the fast path reads, and what holds there. -/
theorem row_factsN {A : Anch} (hS : Std A) (hA : ∀ p < A.N, A.ok p = true)
    {ok : ℕ → List ℕ → Bool} {cs : List Col} (hT : TabOKc A ok cs)
    (hok : ∀ p w ws, ok p (w :: ws) = true → wsOK A w ws = true) (hl : 1 ≤ cs.length)
    {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ xMax A.asn) :
    ∃ p w ws, (w :: ws).length = cs.length ∧ ok p (w :: ws) = true ∧
      inputsN A.asn cs x = (w :: ws).reverse.map SL.word ++ [hi x 27, x] ∧ wsOK A w ws = true ∧
      |val x| * 2 ^ 256 ≤ rowR A p ∧ Fin64 (SL.word w) ∧ |val (SL.word w)| ≤ 65536 ∧
      |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ tM A p (num 64 w) ∧
      |val x * pv (ws.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w)) - F A.asn (val x)| * 2 ^ 256 ≤
        rowB A p w ws * |val x| := by
  obtain ⟨p, hp, hW, hr⟩ := red_specN hS fx hx
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn (hS.N ▸ hp)
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  have hlen : (rowWs cs (rowOf A.asn p)).length = cs.length := by simp [rowWs]
  have hi : inputsN A.asn cs x = (rowWs cs (rowOf A.asn p)).reverse.map SL.word ++ [hi x 27, x] := by
    unfold inputsN rowWs
    congr 1
    rw [← List.map_reverse, ← List.map_reverse, List.map_map]
    refine List.map_congr_left fun c hc' => ?_
    have := List.all_eq_true.1 hT.1 c (List.mem_reverse.1 hc')
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [col_at (by unfold nR; split_ifs <;> norm_num) this.1.1 this.1.2 this.2 (by rw [hr]; exact r1), hr]
    rfl
  generalize rowWs cs (rowOf A.asn p) = ws at hrow hlen hi
  match ws, hlen, hrow, hi with
  | [], h, _, _ => simp at h; omega
  | w :: cw, hlen, hrow, hi =>
    have hws := hok _ _ _ hrow
    obtain ⟨⟨fw, hwb⟩, -, a1, a2⟩ := ws_spec hA hS.le hp hws hW
    have hS64 : A.S ≤ 64 := by
      simp only [wsOK, Bool.and_eq_true, decide_eq_true_eq] at hws; exact hws.1.1.1
    exact ⟨p, w, cw, hlen, hrow, hi, hws, rowR_ge hS64 hW, fw, hwb, a1, a2⟩

private theorem sq_big {A : Anch} {x : ℝ} (hx : x ^ 2 ≤ xMax A.asn) : x ^ 2 ≤ 65536 :=
  hx.trans (by unfold xMax; split_ifs <;> norm_num)

private theorem shr_ge (a n : ℕ) : (a : ℝ) / 2 ^ n - 1 ≤ ((a >>> n : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) (Nat.two_pow_pos n)
  rw [Nat.shiftRight_eq_div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have : (a : ℝ) ≤ ((a / 2 ^ n * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h.le
  push_cast at this ⊢
  linarith only [this]

/-- The bounds of `t = x·x - w`. -/
private theorem t4 {w : ℕ} (hw : numOK 64 w = true) {x : Binary64} (fx : Fin64 x) (hx : val x ^ 2 ≤ 65536)
    (hwb : |val (SL.word w)| ≤ 65536) {T : ℕ} (hT : |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ T) :
    Fin64 (x * x - SL.word w) ∧
      |val (x * x - SL.word w) - (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eT T w := by
  obtain ⟨fw, vw⟩ := num_val hw
  obtain ⟨ft, et⟩ := t_plain fx hx fw hwb
  refine ⟨ft, ?_⟩
  have hn : |val (SL.word w)| * 2 ^ 64 = ((num 64 w).natAbs : ℝ) := by
    rw [vw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_mul_cancel₀ _ (by positivity),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hs := shr_ge ((num 64 w).natAbs * 2 ^ 192 + 3 * T) 53
  have hx2 : val x ^ 2 ≤ |val x ^ 2 - val (SL.word w)| + |val (SL.word w)| := by
    have := abs_add_le (val x ^ 2 - val (SL.word w)) (val (SL.word w))
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg _)] at this; exact this
  unfold eT
  rw [Nat.cast_add]
  push_cast at hs ⊢
  have k := mul_le_mul_of_nonneg_right et (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  norm_num at k hs hT hn ⊢
  linarith only [k, hs, hT, hn, hx2, Nat.cast_nonneg (α := ℝ) T]

/-- `xh`, among the starting values. -/
private theorem zH {k : ℕ} {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k)
    {b : SL.AV} {y : Binary64} {Y : ℝ} (hb : b.Good (|val x| / 2 ^ k) y Y) :
    SL.Goods (|val x| / 2 ^ k) ([avH k] ++ [b]) ([hi x 27] ++ [y]) ([val (hi x 27)] ++ [Y]) := by
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hx : 1 / 2 ^ 60 ≤ |val x| := hx0.trans (div_le_self (abs_nonneg _) hk)
  obtain ⟨fh, -, -, -, hh⟩ := hi_spec fx (.inr (by
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -60)).trans ?_
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hx)) 27 ⟨by norm_num, by norm_num⟩
  refine ⟨⟨fh, ⟨?_, ?_, ?_, fun h => absurd h (by simp [avH])⟩⟩, hb, trivial⟩
  · simp only [avH, pow_one]
    rw [SL.S_eq]; push_cast; rw [pow_add]
    have := mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    refine this.trans (le_of_eq (by field_simp))
  · simp only [avH, Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp [avH]

/-- **The kernel of the lower tiers** of `atan` and `asin`. -/
theorem ker4n {A : Anch} (hS : Std A) (hA : ∀ p < A.N, A.ok p = true) {k D : ℕ} {cs : List Col}
    (hl : cs.length = 6) (hT : TabOKc A (rowOK4n A k D) cs) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 2 ^ k) (h0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k) (hx : val x ^ 2 ≤ xMax A.asn) :
    Fin64 (kerN A.asn cs ops4n x) ∧ |val (kerN A.asn cs ops4n x) - F A.asn (val x)| * D ≤ |F A.asn (val x)| := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, -, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by simp only [rowOK4n, Bool.and_eq_true] at h; exact h.1) (by omega) fx hx
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl4 : cs'.length = 4 := by simp at hlen; omega
  obtain ⟨ft, et⟩ := t4 (by simp only [wsOK, Bool.and_eq_true] at hws; exact hws.1.1.2) fx (sq_big hx) hwb a1
  unfold kerN
  rw [hi, run4n _ _ _ _ _ hl4]
  simp only [rowOK4n, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hp, hE⟩ := hrow
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have G := runN_good hrun fx ft h1 h0 (by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hk).2 h1)) a1 et (zH fx h0)
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  rw [ideal4n _ _ _ _ _ _ _ hl4] at H
  have e1 := H.e
  have l1 := H.l
  rw [hp, pow_one, SL.S_eq] at e1 l1
  refine ⟨fy, ?_⟩
  set yv := (SL.run mid4n (startN (w :: c0 :: cs') (x * x - SL.word w) [NoFma.hi x 27] x)).getD 0 (SL.word 0)
  set Y := val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set ρ := |val x| / 2 ^ k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hxρ : |val x| = 2 ^ k * ρ := by rw [hρ]; field_simp
  rw [hxρ] at a2
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have hE' : ((y.e : ℝ) + B * 2 ^ k) * (D + 1) ≤ y.l := by exact_mod_cast hE
  have h3 := mul_le_mul_of_nonneg_right hE' hρ0
  have t1 := abs_add_le (val yv - Y) (Y - F A.asn (val x))
  rw [sub_add_sub_cancel] at t1
  have t2 := abs_add_le (F A.asn (val x)) (Y - F A.asn (val x))
  rw [add_sub_cancel] at t2
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t2' := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have k1 : |val yv - F A.asn (val x)| * 2 ^ 256 ≤ (y.e + B * 2 ^ k) * ρ := by linarith only [t1', e1, a2]
  have k2 := mul_le_mul_of_nonneg_right k1 hD0
  have k3 : 0 ≤ (y.e : ℝ) * ρ := by positivity
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  linarith only [k2, h3, t2', l1, a2, k3]

/-- **The kernel of the lower tier of `acos`.** -/
theorem ker4nc {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4nc A D) cs) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    Fin64 (kerN true cs ops4nc x) ∧
      |val (kerN true cs ops4nc x) - Real.arccos (val x)| * D ≤ |Real.arccos (val x)| := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, hR, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by simp only [rowOK4nc, Bool.and_eq_true] at h; exact h.1) (by omega) fx (ha ▸ hx)
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl4 : cs'.length = 4 := by simp at hlen; omega
  obtain ⟨ft, et⟩ := t4 (by simp only [wsOK, Bool.and_eq_true] at hws; exact hws.1.1.2) fx
    (hx.trans (by simp only [xMax, ↓reduceIte]; norm_num)) hwb a1
  rw [ha] at hi a2
  simp only [F, ↓reduceIte] at a2
  unfold kerN
  rw [hi, run4nc _ _ _ _ _ hl4]
  simp only [rowOK4nc, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨-, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i y rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hp, hE⟩ := hrow
  have G := runN_good hrun fx ft (by simpa using h1) (by simpa using h0) (by simpa using hR) a1 et
    (zH fx (by simpa using h0))
  obtain ⟨fy, H⟩ := goods_at G (i := 0) rfl
  rw [ideal4nc _ _ _ _ _ _ _ hl4] at H
  have e1 := H.e
  have l1 := H.l
  rw [hp, pow_zero, mul_one, SL.S_eq] at e1 l1
  refine ⟨fy, ?_⟩
  set yv := (SL.run mid4nc (startN (w :: c0 :: cs') (x * x - SL.word w) [NoFma.hi x 27] x)).getD 0 (SL.word 0)
  set P := val x * pv ((c0 :: cs').map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have a3 : |P - Real.arcsin (val x)| * 2 ^ 256 ≤ B :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  have hE' : ((y.e : ℝ) + B + 2 ^ 203) * (D + 1) ≤ y.l := by exact_mod_cast hE
  obtain ⟨-, -, c4, -⟩ := c_spec
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  set f := Real.arccos (val x)
  set C := val (SL.word 0x3ff921fb54442d18)
  have t0 : |C - P - f| ≤ |C - Real.pi / 2| + |P - Real.arcsin (val x)| := by
    rw [show C - P - f = (C - Real.pi / 2) - (P - Real.arcsin (val x)) by rw [hf]; ring]; exact abs_sub _ _
  have t1 := abs_add_le (val yv - (C - P)) (C - P - f)
  rw [sub_add_sub_cancel] at t1
  have t2 := abs_add_le f (C - P - f)
  rw [add_sub_cancel] at t2
  have t0' := mul_le_mul_of_nonneg_right t0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t1' := mul_le_mul_of_nonneg_right t1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have t2' := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  have c5 : |C - Real.pi / 2| * 2 ^ 256 ≤ 2 ^ 203 := by
    refine (mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)).trans (le_of_eq ?_); norm_num
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have k1 : |val yv - f| * 2 ^ 256 ≤ y.e + B + 2 ^ 203 := by linarith only [t0', t1', e1, a3, c5]
  have k2 := mul_le_mul_of_nonneg_right k1 hD0
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  linarith only [k2, hE', t2', t0', l1, a3, c5, Nat.cast_nonneg (α := ℝ) y.e]

/-- A relative error in ulps. -/
private theorem to_ulp {y f : ℝ} {D p : ℕ} (hD : 2 ^ 53 ≤ 2 ^ p * D) (h : |y - f| * D ≤ |f|) :
    |y - f| ≤ 2 ^ (p : ℤ) * ulp f := by
  have g := ulp_ge f
  rw [zpow_neg, show ((2 : ℝ) ^ (53 : ℤ))⁻¹ = 1 / 2 ^ 53 by norm_num] at g
  have hD' : (2 : ℝ) ^ 53 ≤ 2 ^ p * D := by exact_mod_cast hD
  have k := mul_le_mul_of_nonneg_left hD' (abs_nonneg (y - f))
  have k2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ p * 2 ^ 53)
  rw [zpow_natCast]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 53)
  have e : 2 ^ p * 2 ^ 53 * (1 / 2 ^ 53 * |f|) = 2 ^ p * |f| := by field_simp
  rw [e] at k3
  linarith only [k, k2, k3]

/-! ## The functions of the lower tiers -/

/-- **`atan`.** -/
theorem atan_spec4n {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : ∀ p < A.N, A.ok p = true) {D p : ℕ}
    (hD : 2 ^ 53 ≤ 2 ^ p * D) {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4n A 8 D) cs)
    {slow : Fn1D} (hs : AtanSpec64 slow.run 0) (cold name : String) :
    AtanSpec64 (fnN wLoT wHiT false cs ops4n (v# 0) slow cold name).run p :=
  atan_shell (fun x => fnN_run wLoT wHiT false cs ops4n (v# 0) slow cold name x) (by positivity)
    (fun x fx h1 h0 hx _ => by
      have k := ker4n hS hA hl hT fx h1 h0 (by rwa [ha])
      rw [ha] at k
      simp only [F, Bool.false_eq_true, ↓reduceIte] at k
      exact ⟨k.1, to_ulp hD k.2⟩) hs

/-- **`asin`.** -/
theorem asin_spec4n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D p : ℕ}
    (hD : 2 ^ 53 ≤ 2 ^ p * D) {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4n A 0 D) cs)
    {slow : Fn1D} (hs : AsinSpec64 slow.run 0) (cold name : String) :
    AsinSpec64 (fnN wLoS wHiS true cs ops4n (v# 0) slow cold name).run p :=
  asin_shell (fun x => fnN_run wLoS wHiS true cs ops4n (v# 0) slow cold name x) (by positivity)
    (fun x fx h1 h0 hx _ => by
      have k := ker4n hS hA hl hT fx (by simpa using h1) (by simpa using h0) (by rwa [ha])
      rw [ha] at k
      simp only [F, ↓reduceIte] at k
      exact ⟨k.1, to_ulp hD k.2⟩) hs

/-- **`acos`.** -/
theorem acos_spec4n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D p : ℕ}
    (hD : 2 ^ 53 ≤ 2 ^ p * D) {cs : List Col} (hl : cs.length = 6) (hT : TabOKc A (rowOK4nc A D) cs)
    {slow : Fn1D} (hs : AcosSpec64 slow.run 0) (cold name : String) :
    AcosSpec64 (fnN wLoC wHiS true cs ops4nc (.f64 0x3ff921fb54442d18) slow cold name).run p :=
  acos_shell (fun x => fnN_run wLoC wHiS true cs ops4nc (.f64 0x3ff921fb54442d18) slow cold name x)
    (by positivity) (fun x fx h1 h0 hx =>
      have k := ker4nc hS ha hA hl hT fx h1 h0 hx
      ⟨k.1, to_ulp hD k.2⟩) hs

/-! ## The faithful kernels -/

/-- `t_split` for a word `c_0` of a table. -/
theorem t_c0 {w c0 : ℕ} {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (fw : Fin64 (SL.word w)) (hwb : |val (SL.word w)| ≤ 65536) (hn : numOK 256 c0 = true) (hc : c0OK c0 = true) :
    let xh := hi x 27
    let c := SL.word c0
    let t := (xh * xh - SL.word w) + (x - xh) * (x + xh)
    (Fin64 t ∧ |val t - (val x ^ 2 - val (SL.word w))| ≤
      21 / 10 / 9007199254740992 * |val x ^ 2 - val (SL.word w)| + 1 / 2 ^ 74) ∧
    (Fin64 (xh * c) ∧ |val (xh * c)| ≤ val c * |val x|) ∧
    (Fin64 ((x - xh) * c) ∧ |val x * val c - val (xh * c)| ≤ 1 / 2 ^ 25 * (val c * |val x|) ∧
      |val ((x - xh) * c) - (val x * val c - val (xh * c))| ≤ 1 / 2 ^ 77 * (val c * |val x|)) := by
  obtain ⟨fc, vc⟩ := num_val hn
  simp only [c0OK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c27, c1⟩, c2⟩ := hc
  have hw64 : c0 < 2 ^ 64 := by simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1.1.1
  have hcb : ExecFloat.Binary.toNatBits (SL.word c0) = c0 := toNatBits_ofNatBits_lt _ hw64
  have hhi : hi (SL.word c0) 27 = SL.word c0 := by
    unfold NoFma.hi
    rw [hiWord_eq _ _ (by norm_num), hcb, c27, Nat.sub_zero]
  have hc0 : 1 / 2 ≤ val (SL.word c0) := by
    rw [vc, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 255 ≤ (num 256 c0 : ℝ) := by exact_mod_cast c1
    calc (1 : ℝ) / 2 * 2 ^ 256 = 2 ^ 255 := by ring
      _ ≤ _ := this
  have hc2 : val (SL.word c0) ≤ 2 := by
    rw [vc, div_le_iff₀ (by positivity)]
    have : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast c2
    calc (num 256 c0 : ℝ) ≤ 2 ^ 257 := this
      _ = 2 * 2 ^ 256 := by ring
  exact t_split fx h1 h0 fw hwb fc hhi hc0 hc2

/-- What `t_split` gives, as starting bounds. -/
theorem t8 {w c0 : ℕ} {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (fw : Fin64 (SL.word w)) (hwb : |val (SL.word w)| ≤ 65536) (hn : numOK 256 c0 = true) (hc : c0OK c0 = true)
    {T : ℕ} (hT : |val x ^ 2 - val (SL.word w)| * 2 ^ 256 ≤ T) :
    let xh := hi x 27
    let c := SL.word c0
    let t := (xh * xh - SL.word w) + (x - xh) * (x + xh)
    let ρ := |val x| / 2 ^ 0
    (Fin64 t ∧ |val t - (val x ^ 2 - val (SL.word w))| * 2 ^ 256 ≤ eTs T) ∧ Fin64 (xh * c) ∧
      (1 / 2 ≤ val c ∧ val c * 2 ^ 256 = num 256 c0) ∧
      (1 - 1 / 2 ^ 25) * (val c * |val x|) ≤ |val (xh * c)| ∧
      ∀ {b : SL.AV} {y : Binary64} {Y : ℝ}, b.Good ρ y Y →
        SL.Goods ρ (avP (num 256 c0).toNat ++ [b]) ([(x - xh) * c, xh * c] ++ [y])
          ([val x * val c - val (xh * c), val (xh * c)] ++ [Y]) := by
  intro xh c t ρ
  obtain ⟨fc, vc⟩ := num_val hn
  simp only [c0OK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨c27, c1⟩, c2⟩ := hc
  have hw64 : c0 < 2 ^ 64 := by simp only [numOK, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.1.1.1
  have hcb : ExecFloat.Binary.toNatBits (SL.word c0) = c0 := toNatBits_ofNatBits_lt _ hw64
  have hhi : hi (SL.word c0) 27 = SL.word c0 := by
    unfold NoFma.hi
    rw [hiWord_eq _ _ (by norm_num), hcb, c27, Nat.sub_zero]
  have hc0 : 1 / 2 ≤ val (SL.word c0) := by
    rw [vc, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 255 ≤ (num 256 c0 : ℝ) := by exact_mod_cast c1
    calc (1 : ℝ) / 2 * 2 ^ 256 = 2 ^ 255 := by ring
      _ ≤ _ := this
  have hc2 : val (SL.word c0) ≤ 2 := by
    rw [vc, div_le_iff₀ (by positivity)]
    have : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast c2
    calc (num 256 c0 : ℝ) ≤ 2 ^ 257 := this
      _ = 2 * 2 ^ 256 := by ring
  obtain ⟨⟨ft, et⟩, ⟨fp, bp⟩, ⟨fl, bl, el⟩⟩ := t_split fx h1 h0 fw hwb fc hhi hc0 hc2
  have hcn : val c * 2 ^ 256 = num 256 c0 := by change val (SL.word c0) * _ = _; rw [vc]; field_simp
  have hN : (((num 256 c0).toNat : ℕ) : ℝ) = val c * 2 ^ 256 := by
    rw [hcn]
    have : ((num 256 c0).toNat : ℤ) = num 256 c0 := Int.toNat_of_nonneg ((by norm_num : (0 : ℤ) ≤ 2 ^ 255).trans c1)
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hρ : ρ = |val x| := by simp [ρ]
  have hx0 := abs_nonneg (val x)
  refine ⟨⟨ft, ?_⟩, fp, ⟨hc0, hcn⟩, ?_, fun hb => ⟨⟨fl, ⟨?_, ?_, ?_, fun h => absurd h (by simp)⟩⟩,
    ⟨fp, ⟨?_, ?_, ?_, fun h => absurd h (by simp)⟩⟩, hb, trivial⟩⟩
  · have hs := shr_ge (3 * T) 53
    unfold eTs
    rw [Nat.cast_add]
    push_cast at hs ⊢
    have k := mul_le_mul_of_nonneg_right et (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at k hs hT ⊢
    linarith only [k, hs, hT, Nat.cast_nonneg (α := ℝ) T]
  · have := abs_add_le (val (xh * c)) (val x * val c - val (xh * c))
    rw [add_sub_cancel, abs_mul, abs_of_pos (by linarith only [hc0] : 0 < val c)] at this
    linarith only [this, bl]
  · simp only [pow_one]; rw [SL.S_eq, hρ, Nat.cast_add]
    have hs := shr_ge (num 256 c0).toNat 25
    rw [hN] at hs
    have k := mul_le_mul_of_nonneg_right hs hx0
    have k2 := mul_le_mul_of_nonneg_right bl (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    push_cast at k ⊢
    refine k2.trans ?_
    linarith only [k]
  · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp only [pow_one]; rw [SL.S_eq, hρ, Nat.cast_add]
    have hs := shr_ge (num 256 c0).toNat 77
    rw [hN] at hs
    have k := mul_le_mul_of_nonneg_right hs hx0
    have k2 := mul_le_mul_of_nonneg_right el (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    push_cast at k ⊢
    refine k2.trans ?_
    linarith only [k]
  · simp only [pow_one]; rw [SL.S_eq, hρ, hN]
    have k2 := mul_le_mul_of_nonneg_right bp (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    refine k2.trans (le_of_eq ?_); ring
  · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
  · simp

/-- **The faithful kernel of `asin`.** -/
theorem ker8n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 9 * 2 ^ 51 ≤ D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOK8n A D) cs) {x : Binary64}
    (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    Fin64 (kerN true cs ops8n x) ∧
      |val (kerN true cs ops8n x) - Real.arcsin (val x)| ≤ ulp (Real.arcsin (val x)) := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, -, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK8n] at h
      | _ :: _ => simp only [rowOK8n, Bool.and_eq_true] at h; exact h.1.1) (by omega) fx (ha ▸ hx)
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl8 : cs'.length = 8 := by simp at hlen; omega
  rw [ha] at hi a2
  simp only [F, ↓reduceIte] at a2
  simp only [rowOK8n, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨⟨-, hc⟩, hrow⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true] at hws; exact List.all_eq_true.1 hws.2 c0 (by simp)
  obtain ⟨⟨ft, et⟩, fp, ⟨hc0, hcn⟩, hpl, hz⟩ := t8 fx h1 h0 fw hwb hn hc a1
  unfold kerN
  rw [hi, run8n _ _ _ _ _ hl8]
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i L rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hp, hE⟩, hm⟩ := hrow
  have G := runN_good hrun fx ft (by simpa using h1) (by simpa using h0) (by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_zero, div_one]
    exact mul_le_of_le_one_left (by positivity) h1) a1 et hz
  obtain ⟨fL, H⟩ := goods_at G (i := 0) rfl
  rw [ideal8n _ _ _ _ _ _ _ _ _ hl8] at H
  have e1 := H.e
  have m1 := H.val_le
  rw [hp, pow_one, SL.S_eq, pow_zero, div_one] at e1 m1
  set Lv := (SL.run mid8n (startN (w :: c0 :: cs') _ _ x)).getD 0 (SL.word 0)
  set P := NoFma.hi x 27 * SL.word c0
  set c := val (SL.word c0)
  set Q := pv (cs'.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set Tv := val x ^ 2 - val (SL.word w)
  rw [List.map_cons, pv] at a2
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have hD0 : (9 * 2 ^ 51 : ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0 : ℝ) < D := by linarith only [hD0]
  have hE' : ((L.e : ℝ) + B) * D ≤ c * 2 ^ 256 := by rw [hcn]; exact_mod_cast hE
  have hx0 := abs_nonneg (val x)
  set f := Real.arcsin (val x)
  have hfx : |val x| ≤ |f| := abs_le_arcsin h1
  -- before the last rounding
  have k1 : |val P + val Lv - f| * 2 ^ 256 ≤ (L.e + B) * |val x| := by
    have t := abs_add_le (val Lv - (val x * c - val P + val x * (Tv * Q))) (val x * (c + Tv * Q) - f)
    rw [show val Lv - (val x * c - val P + val x * (Tv * Q)) + (val x * (c + Tv * Q) - f) = val P + val Lv - f
      by ring] at t
    have t' := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    linarith only [t', e1, a2]
  have k2 : |val P + val Lv - f| * D ≤ c * |val x| := by
    have k3 := mul_le_mul_of_nonneg_right k1 hDp.le
    have k4 := mul_le_mul_of_nonneg_right hE' hx0
    exact le_of_mul_le_mul_right (by linarith only [k3, k4]) (by positivity : (0 : ℝ) < 2 ^ 256)
  have hm' : ((L.m : ℝ) + L.e) * 16 ≤ c * 2 ^ 256 := by rw [hcn]; exact_mod_cast hm
  have k5 : |val Lv| ≤ 1 / 16 * (c * |val x|) := by
    have k6 := mul_le_mul_of_nonneg_right hm' hx0
    exact le_of_mul_le_mul_right (by linarith only [m1, k6]) (by positivity : (0 : ℝ) < 2 ^ 256)
  have hcx : 0 ≤ c * |val x| := mul_nonneg (by linarith only [hc0]) hx0
  have k7 : |val P + val Lv - f| ≤ 1 / (9 * 2 ^ 51) * (c * |val x|) := by
    have := (mul_le_mul_of_nonneg_left hD0 (abs_nonneg (val P + val Lv - f))).trans k2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact this
  -- `x·c_0` against `f`
  have k8 : c * |val x| ≤ 1067 / 1000 * |f| := by
    have t1 := abs_sub (val P + val Lv - f) (val Lv - f)
    have t2 := abs_sub (val Lv) f
    rw [show val P + val Lv - f - (val Lv - f) = val P by ring] at t1
    norm_num at k7 hpl
    linarith only [t1, t2, k5, k7, hpl, hcx]
  have hf4 : |f| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [Real.arcsin_le_pi_div_two (val x),
      Real.neg_pi_div_two_le_arcsin (val x), Real.pi_le_four]
  have ff : Fin64 (P + Lv) := add_fin fp fL (by
    have t1 := abs_le_of_sub k7
    have : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (8 : ℝ) = 2 ^ (3 : ℤ) := by norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at t1
    linarith only [t1, k8, hf4, this])
  refine ⟨ff, ?_⟩
  rw [add_val ff]
  refine Mathri.F64.faithful (k7.trans ?_)
  have g := ulp_ge f
  rw [zpow_neg] at g
  norm_num at g ⊢
  linarith only [g, k8, abs_nonneg f]

/-- **The faithful kernel of `acos`.** -/
theorem ker8nc {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 2 ^ 54 ≤ D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOK8nc A D) cs) {x : Binary64}
    (fx : Fin64 x) (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    Fin64 (kerN true cs ops8nc x) ∧
      |val (kerN true cs ops8nc x) - Real.arccos (val x)| ≤ ulp (Real.arccos (val x)) := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, hR, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK8nc] at h
      | _ :: _ => simp only [rowOK8nc, Bool.and_eq_true] at h; exact h.1.1) (by omega) fx (ha ▸ hx)
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp at h; omega
  | c0 :: cs', hlen, hrow, a2, hws =>
  have hl8 : cs'.length = 8 := by simp at hlen; omega
  rw [ha] at hi a2
  simp only [F, ↓reduceIte] at a2
  simp only [rowOK8nc, Poly.forceN_eq, Bool.and_eq_true] at hrow
  obtain ⟨⟨-, hc⟩, hrow⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true] at hws; exact List.all_eq_true.1 hws.2 c0 (by simp)
  obtain ⟨⟨ft, et⟩, fp, ⟨hc0, hcn⟩, hpl, hz⟩ := t8 fx h1 h0 fw hwb hn hc a1
  unfold kerN
  rw [hi, run8nc _ _ _ _ _ hl8]
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i L _ _ _ s rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨pL, ps⟩, hE⟩ := hrow
  have G := runN_good hrun fx ft (by simpa using h1) (by simpa using h0) (by simpa using hR) a1 et hz
  obtain ⟨fL, HL⟩ := goods_at G (i := 0) rfl
  obtain ⟨fs, Hs⟩ := goods_at G (i := 4) rfl
  obtain ⟨i1, i2⟩ := ideal8nc w c0 cs' x _ (NoFma.hi x 27 * SL.word c0) ((x - NoFma.hi x 27) * SL.word c0)
    (val x ^ 2 - val (SL.word w)) (val x * val (SL.word c0) - val (NoFma.hi x 27 * SL.word c0)) hl8
  rw [i1] at Hs
  have e1 := HL.e
  have m1 := HL.m
  have l1 := Hs.l
  rw [pL, pow_zero, mul_one, SL.S_eq] at e1 m1
  rw [ps, pow_zero, mul_one, SL.S_eq] at l1
  set Lv := (SL.run mid8nc (startN (w :: c0 :: cs') _ _ x)).getD 0 (SL.word 0)
  set sv := (SL.run mid8nc (startN (w :: c0 :: cs') _ _ x)).getD 4 (SL.word 0)
  set Li := (SL.irun mid8nc _ _).getD 0 0
  set c := val (SL.word c0)
  set Q := pv (cs'.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set Tv := val x ^ 2 - val (SL.word w)
  rw [List.map_cons, pv] at a2
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = rowB A p w (c0 :: cs') := ⟨_, rfl⟩
  rw [← hB] at a2 hE
  have hE' : ((L.e : ℝ) + B + 2 ^ 166) * D + (L.e + B + 2 ^ 166) + L.m + L.e ≤ s.l := by exact_mod_cast hE
  have a3 : |val x * (c + Tv * Q) - Real.arcsin (val x)| * 2 ^ 256 ≤ B :=
    a2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  have c4 := c_spec.2.2.2
  have hf := Real.arccos_eq_pi_div_two_sub_arcsin (val x)
  have hf0 := Real.arccos_nonneg (val x)
  have hf4 := f_le (val x)
  set f := Real.arccos (val x)
  have k : |val sv + val Lv - f| * 2 ^ 256 ≤ L.e + B + 2 ^ 166 := by
    have e : val sv + val Lv - f = (val Lv - Li) + -(val x * (c + Tv * Q) - Real.arcsin (val x)) +
        (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2) := by
      rw [hf]; linear_combination i2
    have t1 := abs_add_le (val Lv - Li + -(val x * (c + Tv * Q) - Real.arcsin (val x)))
      (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2)
    have t2 := abs_add_le (val Lv - Li) (-(val x * (c + Tv * Q) - Real.arcsin (val x)))
    rw [abs_neg] at t2
    rw [← e] at t1
    have c5 := mul_le_mul_of_nonneg_right c4 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    norm_num at c5 e1 a3 ⊢
    linarith only [t1, t2, c5, e1, a3]
  have hD' : (0 : ℝ) < D := by exact_mod_cast lt_of_lt_of_le (by norm_num) hD
  have t3 : |val sv| ≤ |val sv + val Lv - f| + |val Lv - Li| + |Li| + f := by
    have q1 := abs_add_le (val sv + val Lv - f) (f - val Lv)
    have q2 := abs_sub f (val Lv)
    have q3 := abs_add_le (val Lv - Li) Li
    rw [show val sv + val Lv - f + (f - val Lv) = val sv by ring] at q1
    rw [sub_add_cancel] at q3
    rw [abs_of_nonneg hf0] at q2
    linarith only [q1, q2, q3]
  have t4 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  refine NearS.faithful hD ⟨sv, Lv, rfl, fs, fL, ?_, hf0⟩ hf4
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hD']
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
  have t5 := mul_le_mul_of_nonneg_right k hD'.le
  linarith only [t4, t5, k, hE', l1, m1, e1]

/-! ## The faithful functions -/

/-- **`asin_p0`.** -/
theorem asin_spec8n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 9 * 2 ^ 51 ≤ D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOK8n A D) cs)
    {slow : Fn1D} (hs : AsinSpec64 slow.run 0) (cold name : String) :
    AsinSpec64 (fnN wLoS wHiS true cs ops8n (v# 0) slow cold name).run 0 :=
  asin_shell (fun x => fnN_run wLoS wHiS true cs ops8n (v# 0) slow cold name x) le_rfl
    (fun x fx h1 h0 hx _ => by rw [zpow_zero, one_mul]; exact ker8n hS ha hA hD hl hT fx h1 h0 hx) hs

/-- **`acos_p0`.** -/
theorem acos_spec8n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true) {D : ℕ}
    (hD : 2 ^ 54 ≤ D) {cs : List Col} (hl : cs.length = 10) (hT : TabOKc A (rowOK8nc A D) cs)
    {slow : Fn1D} (hs : AcosSpec64 slow.run 0) (cold name : String) :
    AcosSpec64 (fnN wLoC wHiS true cs ops8nc (.f64 0x3ff921fb54442d18) slow cold name).run 0 :=
  acos_shell (fun x => fnN_run wLoC wHiS true cs ops8nc (.f64 0x3ff921fb54442d18) slow cold name x) le_rfl
    (fun x fx h1 h0 hx => by rw [zpow_zero, one_mul]; exact ker8nc hS ha hA hD hl hT fx h1 h0 hx) hs

end Mathri.Atan.Geo
