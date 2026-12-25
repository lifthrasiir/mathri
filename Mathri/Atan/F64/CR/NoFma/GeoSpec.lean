/-
**The correctly rounded binary64 `asin` and `acos` on cells of `x²` without FMA** (`Mathri.Atan.Geo.crFnN`),
given a correctly rounded slow path and a table whose rows pass (`rowOK9n`, `rowOK9nc`): as with FMA
(`Mathri.Atan.F64.CR.GeoSpec`), from the halves of `x` (`Mathri.Atan.Geo.t_split`). No axiom of its own.
-/
module

public import Mathri.Atan.F64.CR.NoFma.GeoFn
public import Mathri.Atan.F64.CR.GeoSpec
public import Mathri.Atan.F64.NoFma.GeoSpec
import Mathri.Atan.F64.CR.GeoErr
import Mathri.Atan.F64.CR.NoFma.GeoErr
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- `q` is within `3.1·2^-53` of what it stands for, relatively, and at most `16`. -/
def qOKn (q : SL.AV) : Bool :=
  decide (q.p = 0) && decide (q.e * (10 * 2 ^ 53) ≤ 31 * q.l) && decide (q.m ≤ 2 ^ 260)

/-- What `asin` asks of a row. -/
def rowOK9n (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 &&
    decide ((rowB A p w (c0 :: cs) : ℤ) * 2 ^ 61 ≤ num 256 c0) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (2 ^ 256) 0 T (eTs T) (avP (num 256 c0).toNat) mid9n ws with
      | some (L :: _ :: _ :: q :: _) => qOKn q && decide (L.m + L.e ≤ 2 ^ 256)
      | _ => false)
  | _ => false

/-- What `acos` asks of a row. -/
def rowOK9nc (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && c0OK c0 && decide (rowB A p w (c0 :: cs) * 5 ≤ 2 ^ 197) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runN (2 ^ 256) 0 T (eTs T) (avP (num 256 c0).toNat) mid9nc ws with
      | some (L :: _ :: _ :: se :: s :: _ :: _ :: q :: _) => qOKn q && decide (L.m + L.e ≤ 2 ^ 256) &&
          decide (se.e = 0) && decide (se.m ≤ 2 ^ 205) && decide (s.m + s.e ≤ 2 ^ 258)
      | _ => false)
  | _ => false

/-! ## What the operations are -/

/-- The operations, one by one. -/
local macro "opsN " m:ident ", " o:ident : tactic => `(tactic| (
  simp only [$m:ident, $o:ident, startN, SL.run, SL.Op.eval, SL.Arg.get, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]))

private theorem run9n (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 9) :
    let c := SL.word c0
    let t := (xh * xh - SL.word w) + (x - xh) * (x + xh)
    let vs := SL.run ops9n ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])
    let l := SL.run mid9n (startN (w :: c0 :: cs) t [(x - xh) * c, xh * c] x)
    vs.getD 22 (SL.word 0) = xh * c ∧ vs.getD 0 (SL.word 0) = l.getD 0 (SL.word 0) ∧
      l.getD 0 (SL.word 0) = (x - xh) * c + l.getD 1 (SL.word 0) ∧
      l.getD 1 (SL.word 0) = x * t * l.getD 3 (SL.word 0) ∧ l.getD 2 (SL.word 0) = x * t := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> opsN ops9n, mid9n

private theorem run9nc (w c0 : ℕ) (cs : List ℕ) (x xh : Binary64) (h : cs.length = 9) :
    let c := SL.word c0
    let t := (xh * xh - SL.word w) + (x - xh) * (x + xh)
    let vs := SL.run ops9nc ((w :: c0 :: cs).reverse.map SL.word ++ [xh, x])
    let l := SL.run mid9nc (startN (w :: c0 :: cs) t [(x - xh) * c, xh * c] x)
    vs.getD 4 (SL.word 0) = l.getD 4 (SL.word 0) ∧ vs.getD 0 (SL.word 0) = l.getD 0 (SL.word 0) ∧
      l.getD 0 (SL.word 0) = l.getD 1 (SL.word 0) + l.getD 2 (SL.word 0) ∧
      l.getD 1 (SL.word 0) = l.getD 3 (SL.word 0) - (x - xh) * c ∧
      l.getD 2 (SL.word 0) = SL.word 0x3c91a62633145c07 - l.getD 5 (SL.word 0) ∧
      l.getD 5 (SL.word 0) = x * t * l.getD 7 (SL.word 0) ∧ l.getD 6 (SL.word 0) = x * t := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> opsN ops9nc, mid9nc

/-- The ideals, as polynomials. -/
local macro "idealN " m:ident : tactic => `(tactic| (
  simp only [$m:ident, startN, startNI, SL.irun, SL.run, SL.Op.ideal, SL.Arg.ideal, SL.Op.eval, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, pv]
  ring))

private theorem ideal9n (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ) (h : cs.length = 9) :
    (SL.irun mid9n (startN (w :: c0 :: cs) t [pl, p] x) (startNI (w :: c0 :: cs) T [Pl, val p] (val x))).getD 3 0 =
      pv (cs.map fun c => val (SL.word c)) T := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ => idealN mid9n

private theorem ideal9nc (w c0 : ℕ) (cs : List ℕ) (x t p pl : Binary64) (T Pl : ℝ) (h : cs.length = 9) :
    let Is := SL.irun mid9nc (startN (w :: c0 :: cs) t [pl, p] x) (startNI (w :: c0 :: cs) T [Pl, val p] (val x))
    let s := (SL.run mid9nc (startN (w :: c0 :: cs) t [pl, p] x)).getD 4 (SL.word 0)
    Is.getD 7 0 = pv (cs.map fun c => val (SL.word c)) T ∧
      Is.getD 3 0 = val (SL.word 0x3ff921fb54442d18) - val p - val s := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨?_, ?_⟩ <;> idealN mid9nc

/-! ## The kernels -/

/-- `q`, from its bounds. -/
private theorem q_specN {ρ : ℝ} {a : SL.AV} {q : Binary64} {Q : ℝ} (h : qOKn a = true) (H : a.Good ρ q Q) :
    Fin64 q ∧ |val q - Q| ≤ 31 / 10 / 9007199254740992 * |Q| ∧ |Q| ≤ 2 ^ 4 := by
  simp only [qOKn, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, he⟩, hm⟩ := h
  obtain ⟨f, H⟩ := H
  have h1 := H.e; have h2 := H.l; have h3 := H.m
  rw [hp, pow_zero, mul_one, SL.S_eq] at h1 h2 h3
  have he' : (a.e : ℝ) * (10 * 2 ^ 53) ≤ 31 * a.l := by exact_mod_cast he
  have hm' : (a.m : ℝ) ≤ 2 ^ 4 * 2 ^ 256 := by
    have : a.m ≤ 2 ^ 4 * 2 ^ 256 := hm.trans (by norm_num)
    exact_mod_cast this
  refine ⟨f, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at h1 h2 he' ⊢; linarith only [h1, h2, he']
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    exact h3.trans hm'

/-- **The kernel of `asin`.** -/
theorem ker9n {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9n A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.run ops9n (inputsN true (cols9 T U) x)
    let s := vs.getD 22 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧ 1 / 2 ^ 70 ≤ |val s| ∧
      |val s + val L - Real.arcsin (val x)| ≤
        84 / 10 / 9007199254740992 * |val L| + 6 / 10 / 2 ^ 60 * |val s| := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, -, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9n] at h
      | _ :: _ => simp only [rowOK9n, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) fx (ha ▸ hx)
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2, hws =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  rw [ha] at hi a2
  simp only [F, ↓reduceIte] at a2
  simp only [rowOK9n, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨-, hc⟩, hB⟩, hrow⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true] at hws; exact List.all_eq_true.1 hws.2 c0 (by simp)
  obtain ⟨⟨ft, et⟩, fp, ⟨hc0, hcn⟩, hpl, hz⟩ := t8 fx h1 h0 fw hwb hn hc a1
  obtain ⟨⟨-, et'⟩, ⟨-, bp⟩, ⟨fl, bl, el⟩⟩ := t_c0 fx h1 h0 fw hwb hn hc
  obtain ⟨r1, r2, r3, r4, r5⟩ := run9n w c0 cs x (NoFma.hi x 27) hl9
  dsimp only
  rw [hi, r1, r2]
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hq, hL⟩ := hrow
  have G := runN_good hrun fx ft (by simpa using h1) (by simpa using h0) (by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_zero, div_one]
    exact mul_le_of_le_one_left (by positivity) h1) a1 et hz
  have G3 := goods_at G (i := 3) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨g1, -⟩ := goods_at G (i := 1) rfl
  obtain ⟨g2, -⟩ := goods_at G (i := 2) rfl
  rw [ideal9n _ _ _ _ _ _ _ _ _ hl9] at G3
  obtain ⟨fq, eq, bQ⟩ := q_specN hq G3
  obtain ⟨fL, bL⟩ := size_spec (by positivity) (by simpa using h1) hL G0
  set c := val (SL.word c0)
  set P := NoFma.hi x 27 * SL.word c0
  set pl := (x - NoFma.hi x 27) * SL.word c0
  set t := NoFma.hi x 27 * NoFma.hi x 27 - SL.word w + (x - NoFma.hi x 27) * (x + NoFma.hi x 27)
  set l := SL.run mid9n (startN (w :: c0 :: cs) t [pl, P] x)
  set L := l.getD 0 (SL.word 0)
  set r := l.getD 1 (SL.word 0)
  set q := l.getD 3 (SL.word 0)
  rw [r5] at g2
  have hx0 := abs_nonneg (val x)
  have hcx : 1 / 2 * |val x| ≤ c * |val x| := mul_le_mul_of_nonneg_right hc0 hx0
  have hB' : |val x * (c + (val x ^ 2 - val (SL.word w)) * pv (cs.map fun c => val (SL.word c))
      (val x ^ 2 - val (SL.word w))) - Real.arcsin (val x)| ≤ c * |val x| / 2 ^ 61 := by
    rw [List.map_cons, pv] at a2
    have h2 : (rowB A p w (c0 :: cs) : ℝ) * 2 ^ 61 ≤ c * 2 ^ 256 := by rw [hcn]; exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_right h2 hx0
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h3 ⊢; linarith only [a2, h3]
  have em : |val (x * t) - val x * val t| ≤ u * |val x * val t| + η := by
    rw [mul_val g2]; exact roundAt_err _
  have er : |val r - val (x * t) * val q| ≤ u * |val (x * t) * val q| + η := by
    rw [r4] at g1 ⊢; rw [mul_val g1]; exact roundAt_err _
  have eL : |val L - (val pl + val r)| ≤ u * |val pl + val r| + η := by
    rw [r3] at fL ⊢; rw [add_val fL]; exact roundAt_err _
  have E := geo_realN h0 bQ et' (weak300 em) eq (weak300 er)
  replace eL := weak300 eL
  set Q := pv (cs.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set Tv := val x ^ 2 - val (SL.word w)
  have l0 := abs_nonneg (val L)
  have k0 : |val pl| ≤ 11 / 10 / 2 ^ 25 * (c * |val x|) := by
    have := abs_le_of_sub el; linarith only [this, bl, hcx, hx0]
  have k1 : |val pl + val r| ≤ 1000001 / 1000000 * |val L| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (val pl + val r) (val L)
    rw [abs_sub_comm] at this
    linarith only [this, eL, l0]
  have k2 : |val r| ≤ |val pl + val r| + |val pl| := by
    have := abs_sub (val pl + val r) (val pl); rwa [add_sub_cancel_left] at this
  have hs1 : (1 - 1 / 2 ^ 25) * (c * |val x|) ≤ |val P| := hpl
  refine ⟨fp, fL, ?_, ?_, ?_, ?_⟩
  · have hc2 : c ≤ 2 := by
      have := hc; simp only [c0OK, Bool.and_eq_true, decide_eq_true_eq] at this
      have h' : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast this.2
      rw [← hcn] at h'
      refine le_of_mul_le_mul_right (h'.trans (le_of_eq (by ring))) (by positivity : (0 : ℝ) < 2 ^ 256)
    have := mul_le_mul hc2 h1 hx0 (by norm_num)
    linarith only [this, bp]
  · exact le_of_mul_le_mul_right (bL.trans_eq (one_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
  · linarith only [hs1, hcx, h0]
  · have e : val P + val L - Real.arcsin (val x) = (val L - (val pl + val r)) + (val r - val x * (Tv * Q)) +
        (val pl - (val x * c - val P)) + (val x * (c + Tv * Q) - Real.arcsin (val x)) := by ring
    have k := abs_add4 (val L - (val pl + val r)) (val r - val x * (Tv * Q)) (val pl - (val x * c - val P))
      (val x * (c + Tv * Q) - Real.arcsin (val x))
    rw [e]
    linarith only [k, eL, E, el, hB', k0, k1, k2, hs1, hcx, h0, l0]

/-- **The kernel of `acos`.** -/
theorem ker9nc {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9nc A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.run ops9nc (inputsN true (cols9 T U) x)
    let s := vs.getD 4 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧
      |val s + val L - Real.arccos (val x)| ≤
        94 / 10 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 61 := by
  obtain ⟨p, w, ws, hlen, hrow, hi, hws, -, fw, hwb, a1, a2⟩ := row_factsN hS hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9nc] at h
      | _ :: _ => simp only [rowOK9nc, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) fx (ha ▸ hx)
  match ws, hlen, hrow, a2, hws with
  | [], h, _, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2, hws =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  rw [ha] at hi a2
  simp only [F, ↓reduceIte] at a2
  simp only [rowOK9nc, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨-, hc⟩, hB⟩, hrow⟩ := hrow
  have hn : numOK 256 c0 = true := by
    simp only [wsOK, Bool.and_eq_true] at hws; exact List.all_eq_true.1 hws.2 c0 (by simp)
  obtain ⟨⟨ft, et⟩, fp, ⟨hc0, hcn⟩, hpl, hz⟩ := t8 fx h1 h0 fw hwb hn hc a1
  obtain ⟨⟨-, et'⟩, ⟨-, bp⟩, ⟨fl, bl, el⟩⟩ := t_c0 fx h1 h0 fw hwb hn hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run9nc w c0 cs x (NoFma.hi x 27) hl9
  dsimp only
  rw [hi, r1, r2]
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL _ _ ase as _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨hq, hL⟩, hse⟩, hsm⟩, hs⟩ := hrow
  have G := runN_good hrun fx ft (by simpa using h1) (by simpa using h0) (by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_zero, div_one]
    exact mul_le_of_le_one_left (by positivity) h1) a1 et hz
  obtain ⟨i7, i3⟩ := ideal9nc w c0 cs x (NoFma.hi x 27 * NoFma.hi x 27 - SL.word w + (x - NoFma.hi x 27) *
    (x + NoFma.hi x 27)) (NoFma.hi x 27 * SL.word c0) ((x - NoFma.hi x 27) * SL.word c0)
    (val x ^ 2 - val (SL.word w)) (val x * val (SL.word c0) - val (NoFma.hi x 27 * SL.word c0)) hl9
  have G7 := goods_at G (i := 7) rfl
  have G4 := goods_at G (i := 4) rfl
  have G3 := goods_at G (i := 3) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨g1, -⟩ := goods_at G (i := 1) rfl
  obtain ⟨g2, -⟩ := goods_at G (i := 2) rfl
  obtain ⟨g5, -⟩ := goods_at G (i := 5) rfl
  obtain ⟨g6, -⟩ := goods_at G (i := 6) rfl
  rw [i7] at G7
  obtain ⟨fq, eq, bQ⟩ := q_specN hq G7
  have hρ : |val x| / 2 ^ 0 ≤ 1 := by simpa using h1
  obtain ⟨fL, bL⟩ := size_spec (by positivity) hρ hL G0
  obtain ⟨fs, bs⟩ := size_spec (by positivity) hρ hs G4
  obtain ⟨fse, bse⟩ := size_spec (by positivity) hρ (by rw [hse]; exact hsm) G3
  have ese := G3.2.e
  rw [hse, Nat.cast_zero, zero_mul, SL.S_eq, i3] at ese
  set c := val (SL.word c0)
  set P := NoFma.hi x 27 * SL.word c0
  set pl := (x - NoFma.hi x 27) * SL.word c0
  set t := NoFma.hi x 27 * NoFma.hi x 27 - SL.word w + (x - NoFma.hi x 27) * (x + NoFma.hi x 27)
  set l := SL.run mid9nc (startN (w :: c0 :: cs) t [pl, P] x)
  set L := l.getD 0 (SL.word 0)
  set y1 := l.getD 1 (SL.word 0)
  set y2 := l.getD 2 (SL.word 0)
  set se := l.getD 3 (SL.word 0)
  set s := l.getD 4 (SL.word 0)
  set r := l.getD 5 (SL.word 0)
  set q := l.getD 7 (SL.word 0)
  rw [r7] at g6
  have hx0 := abs_nonneg (val x)
  have vse : val se = val (SL.word 0x3ff921fb54442d18) - val P - val s := by
    have : |val se - (val (SL.word 0x3ff921fb54442d18) - val P - val s)| ≤ 0 :=
      le_of_mul_le_mul_right (ese.trans_eq (zero_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hse' : |val se| ≤ 1 / 2 ^ 51 := by
    refine le_of_mul_le_mul_right (bse.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  have hcx : c * |val x| ≤ 2 := by
    have hc2 : c ≤ 2 := by
      have := hc; simp only [c0OK, Bool.and_eq_true, decide_eq_true_eq] at this
      have h' : (num 256 c0 : ℝ) ≤ 2 ^ 257 := by exact_mod_cast this.2
      rw [← hcn] at h'
      refine le_of_mul_le_mul_right (h'.trans (le_of_eq (by ring))) (by positivity : (0 : ℝ) < 2 ^ 256)
    have := mul_le_mul hc2 h1 hx0 (by norm_num)
    linarith only [this]
  have hB' : |val x * (c + (val x ^ 2 - val (SL.word w)) * pv (cs.map fun c => val (SL.word c))
      (val x ^ 2 - val (SL.word w))) - Real.arcsin (val x)| ≤ 8 / 10 / 2 ^ 61 := by
    rw [List.map_cons, pv] at a2
    have h2 : (rowB A p w (c0 :: cs) : ℝ) * 5 ≤ 2 ^ 197 := by exact_mod_cast hB
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (rowB A p w (c0 :: cs)))
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at a2 h2 h3 ⊢; linarith only [a2, h2, h3]
  have em : |val (x * t) - val x * val t| ≤ u * |val x * val t| + η := by
    rw [mul_val g6]; exact roundAt_err _
  have er : |val r - val (x * t) * val q| ≤ u * |val (x * t) * val q| + η := by
    rw [r6] at g5 ⊢; rw [mul_val g5]; exact roundAt_err _
  have e1 : |val y1 - (val se - val pl)| ≤ u * |val se - val pl| + η := by
    rw [r4] at g1 ⊢; rw [sub_val g1]; exact roundAt_err _
  have e2 : |val y2 - (val (SL.word 0x3c91a62633145c07) - val r)| ≤
      u * |val (SL.word 0x3c91a62633145c07) - val r| + η := by
    rw [r5] at g2 ⊢; rw [sub_val g2]; exact roundAt_err _
  have eL : |val L - (val y1 + val y2)| ≤ u * |val y1 + val y2| + η := by
    rw [r3] at fL ⊢; rw [add_val fL]; exact roundAt_err _
  have E := geo_realN h0 bQ et' (weak300 em) eq (weak300 er)
  replace e1 := weak300 e1
  replace e2 := weak300 e2
  replace eL := weak300 eL
  have hpi := c_spec.2.2.2
  have hCl : |val (SL.word 0x3c91a62633145c07)| ≤ 1 / 2 ^ 52 := by
    have k := abs_sub (val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2)
      (val (SL.word 0x3ff921fb54442d18) - Real.pi / 2)
    rw [show val (SL.word 0x3ff921fb54442d18) + val (SL.word 0x3c91a62633145c07) - Real.pi / 2 -
      (val (SL.word 0x3ff921fb54442d18) - Real.pi / 2) = val (SL.word 0x3c91a62633145c07) by ring] at k
    linarith only [k, hpi, c_spec.2.2.1]
  set Q := pv (cs.map fun c => val (SL.word c)) (val x ^ 2 - val (SL.word w))
  set Tv := val x ^ 2 - val (SL.word w)
  set Cl := val (SL.word 0x3c91a62633145c07)
  have l0 := abs_nonneg (val L)
  have k0 : |val pl| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub el; linarith only [this, bl, hcx]
  have k1 := abs_sub (val se) (val pl)
  have k2 : |val y1| ≤ 1 / 2 ^ 22 := by have := abs_le_of_sub e1; linarith only [this, k1, k0, hse']
  have k3 : |val y1 + val y2| ≤ 1000001 / 1000000 * |val L| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (val y1 + val y2) (val L)
    rw [abs_sub_comm] at this
    linarith only [this, eL, l0]
  have k4 : |val y2| ≤ |val y1 + val y2| + |val y1| := by
    have := abs_sub (val y1 + val y2) (val y1); rwa [add_sub_cancel_left] at this
  have k5 : |Cl - val r| ≤ 1000001 / 1000000 * |val y2| + 1 / 2 ^ 299 := by
    have := abs_sub_abs_le_abs_sub (Cl - val r) (val y2)
    rw [abs_sub_comm (Cl - val r) (val y2)] at this
    linarith only [this, e2, abs_nonneg (val y2)]
  have k6 : |val r| ≤ |Cl - val r| + |Cl| := by
    have := abs_sub (Cl - val r) Cl; rwa [sub_sub_cancel_left, abs_neg] at this
  refine ⟨fs, fL, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right (bs.trans ?_) (by positivity : (0 : ℝ) < 2 ^ 256); norm_num
  · exact le_of_mul_le_mul_right (bL.trans_eq (one_mul _).symm) (by positivity : (0 : ℝ) < 2 ^ 256)
  · rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    have e : val s + val L - (Real.pi / 2 - Real.arcsin (val x)) =
        ((val L - (val y1 + val y2)) + (val y1 - (val se - val pl)) + (val y2 - (Cl - val r)) -
          (val r - val x * (Tv * Q))) + (-(val pl - (val x * c - val P)) +
          (val (SL.word 0x3ff921fb54442d18) + Cl - Real.pi / 2) -
          (val x * (c + Tv * Q) - Real.arcsin (val x))) := by
      rw [vse]; ring
    have z1 := abs_add_le ((val L - (val y1 + val y2)) + (val y1 - (val se - val pl)) + (val y2 - (Cl - val r)) -
          (val r - val x * (Tv * Q))) (-(val pl - (val x * c - val P)) +
          (val (SL.word 0x3ff921fb54442d18) + Cl - Real.pi / 2) - (val x * (c + Tv * Q) - Real.arcsin (val x)))
    have z2 := abs_sub ((val L - (val y1 + val y2)) + (val y1 - (val se - val pl)) + (val y2 - (Cl - val r)))
          (val r - val x * (Tv * Q))
    have z3 := abs_add_three (val L - (val y1 + val y2)) (val y1 - (val se - val pl)) (val y2 - (Cl - val r))
    have z4 := abs_sub (-(val pl - (val x * c - val P)) +
          (val (SL.word 0x3ff921fb54442d18) + Cl - Real.pi / 2)) (val x * (c + Tv * Q) - Real.arcsin (val x))
    have z5 := abs_add_le (-(val pl - (val x * c - val P))) (val (SL.word 0x3ff921fb54442d18) + Cl - Real.pi / 2)
    rw [abs_neg] at z5
    rw [e]
    linarith only [z1, z2, z3, z4, z5, eL, e1, e2, E, el, hB', hpi, hcx, h1, hse', hCl, k0, k1, k2, k3, k4, k5,
      k6, l0]

/-! ## The test -/

private theorem wK1n_spec : Fin64 (d64 wK1n) ∧ val (d64 wK1n) = 11 / 9007199254740992 := by
  have a := of_decodes (w := wK1n) (q := 11 / 9007199254740992) (by decide +kernel)
  exact ⟨a.1, by rw [a.2]; norm_num⟩

/-- What the test allows, near what it stands for. -/
private theorem tolN_spec (co : Bool) {s L : Binary64} (fs : Fin64 s) (fL : Fin64 L) (hs : |val s| ≤ 8)
    (hL : |val L| ≤ 1) :
    let k := if co then (1 : ℝ) / 2 ^ 61 else |val s| / 2 ^ 60
    Fin64 (tolN co s L) ∧ |val (tolN co s L) - (11 / 9007199254740992 * |val L| + k)| ≤
      1 / 2 ^ 51 * (11 / 9007199254740992 * |val L| + k) + 1 / 2 ^ 298 := by
  obtain ⟨-, ⟨f0, v0⟩, ⟨fc, vc⟩⟩ := wK_spec
  obtain ⟨f1, v1⟩ := wK1n_spec
  obtain ⟨fa, va⟩ := absW64_spec fL
  obtain ⟨fb, vb⟩ := absW64_spec fs
  have l0 := abs_nonneg (val L)
  have s0 := abs_nonneg (val s)
  obtain ⟨fn, en, bn⟩ := rn_mul fa f1 (A := 1) (B := 1) (by rw [va, abs_abs]; exact hL)
    (by rw [v1, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
  replace en := weak300 en
  rw [va, v1, abs_of_nonneg (by positivity : 0 ≤ |val L| * (11 / 9007199254740992))] at en
  unfold tolN
  generalize absW64 L * d64 wK1n = n at *
  have kn := abs_le_of_sub en
  rw [abs_of_nonneg (by positivity : 0 ≤ |val L| * (11 / 9007199254740992))] at kn
  obtain ⟨n1, n2⟩ := abs_le.1 en
  cases co
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fm, em, bm⟩ := rn_mul fb f0 (A := 8) (B := 1) (by rw [vb, abs_abs]; exact hs)
      (by rw [v0, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    obtain ⟨ff, ef, -⟩ := rn_add fn fm bn bm (by norm_num)
    replace em := weak300 em
    replace ef := weak300 ef
    refine ⟨ff, ?_⟩
    rw [vb, v0, show |val s| * (1 / 2 ^ 60) = |val s| / 2 ^ 60 by ring,
      abs_of_nonneg (by positivity : 0 ≤ |val s| / 2 ^ 60)] at em
    generalize absW64 s * d64 wK0 = m at *
    have km := abs_le_of_sub em
    rw [abs_of_nonneg (by positivity : 0 ≤ |val s| / 2 ^ 60)] at km
    obtain ⟨m1, m2⟩ := abs_le.1 em
    have k := abs_add_le (val n) (val m)
    obtain ⟨g1, g2⟩ := abs_le.1 ef
    rw [abs_le]; constructor <;> linarith only [g1, g2, m1, m2, n1, n2, k, kn, km, l0, s0]
  · simp only [↓reduceIte]
    obtain ⟨ff, ef, -⟩ := rn_add fn fc bn (B := 1) (by rw [vc, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    replace ef := weak300 ef
    refine ⟨ff, ?_⟩
    have k := abs_add_le (val n) (val (d64 wK0c))
    rw [vc] at ef k
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 61)] at k
    obtain ⟨g1, g2⟩ := abs_le.1 ef
    rw [abs_le]; constructor <;> linarith only [g1, g2, n1, n2, k, kn, l0]

/-- **An accepted result is the rounding of `f`**, given one for the others. -/
private theorem tryN_spec (co : Bool) {s L z : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (hs0 : co = true ∨ 1 / 2 ^ 70 ≤ |val s|)
    (hE : |val s + val L - f| ≤ 94 / 10 / 9007199254740992 * |val L| +
      if co then 9 / 10 / 2 ^ 61 else 6 / 10 / 2 ^ 60 * |val s|)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt f) :
    Fin64 (tryN co s L z) ∧ val (tryN co s L z) = Model.roundAt fmt f := by
  obtain ⟨fe, ee⟩ := tolN_spec co fs fL hs hL
  have l0 := abs_nonneg (val L)
  unfold tryN
  split_ifs with h
  · have hb := congrArg BitVec.toNat h
    rw [sp64_bits, sp64_bits] at hb
    obtain ⟨g1, g2⟩ := abs_le.1 ee
    cases co
    · simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hE g1 g2 hs0
      have he0 : 0 ≤ val (tolN false s L) := by linarith only [g1, l0, hs0]
      refine geo_test fs fL fe hs hL ?_ ?_ hb <;> rw [abs_of_nonneg he0]
      · linarith only [g2, hL, hs]
      · linarith only [hE, g1, g2, l0, hs0]
    · simp only [↓reduceIte] at hE g1 g2
      have he0 : 0 ≤ val (tolN true s L) := by linarith only [g1, l0]
      refine geo_test fs fL fe hs hL ?_ ?_ hb <;> rw [abs_of_nonneg he0]
      · linarith only [g2, hL]
      · linarith only [hE, g1, g2, l0]
  · exact hz

/-! ## The functions -/

/-- **`asin`**, given a correctly rounded slow path. -/
theorem crAsinN_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9n A) (cols9 T U)) {slow : Fn1D}
    (hs : AsinSpec64CR slow.run) (cold name : String) :
    AsinSpec64CR (crFnN false wLoS wHiS T U slow cold name).run := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨k1, k2⟩ := cr_shell (lo := wLoS) (Lo := 1 / 2 ^ 26) (by decide) (by decide)
    (by change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num) (by norm_num) (f := Real.arcsin)
    (crFnN_run false wLoS wHiS T U slow cold name)
    (fun x fx h1 h0 hx => by
      obtain ⟨f1, f2, b1, b2, b3, e⟩ := ker9n hS ha hA hT fx h1 h0 hx
      exact tryN_spec false f1 f2 b1 b2 (.inr b3) (e.trans (by
        simp only [iSn, Bool.false_eq_true, ↓reduceIte]
        linarith only [abs_nonneg (val ((SL.run ops9n (inputsN true (cols9 T U) x)).getD 0 (SL.word 0)))]))
        (s1 x fx h1)) s1
  refine ⟨k1, fun x hx => ?_, fun x fx h0 => ?_⟩
  · rw [k2 x fun h => hx ⟨h.1, h.2.1⟩]; exact s2 x hx
  · rw [k2 x fun h => h.2.2 h0]; exact s3 x fx h0

/-- **`acos`**, given a correctly rounded slow path. -/
theorem crAcosN_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9nc A) (cols9 T U)) {slow : Fn1D}
    (hs : AcosSpec64CR slow.run) (cold name : String) :
    AcosSpec64CR (crFnN true wLoC wHiS T U slow cold name).run := by
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨k1, k2⟩ := cr_shell (lo := wLoC) (Lo := 1 / 2 ^ 55) (by decide) (by decide)
    (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) (by norm_num) (f := Real.arccos)
    (crFnN_run true wLoC wHiS T U slow cold name)
    (fun x fx h1 h0 hx => by
      obtain ⟨f1, f2, b1, b2, e⟩ := ker9nc hS ha hA hT fx h1 h0 hx
      exact tryN_spec true f1 f2 b1 b2 (.inl rfl) (by simpa [iSn] using e) (s1 x fx h1)) s1
  refine ⟨k1, fun x hx => ?_⟩
  rw [k2 x fun h => hx ⟨h.1, h.2.1⟩]; exact s2 x hx

end Mathri.Atan.Geo
