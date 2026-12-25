/-
**The correctly rounded binary64 `asin` and `acos` on cells of `x²`** (`Mathri.Atan.Geo.crFn`), given a
correctly rounded slow path and a table whose rows pass (`rowOK9`, `rowOK9c`).

Of the bounds that `Mathri.IR.SL.absRun` computes for a row the proof takes that `q` is within `3.1·2^-53` of its
polynomial, relatively, that `s + pl = x·c_0` and `s' + se = C - s` exactly, and sizes; `geo_real` bounds
the rest relatively to `L`, and `geo_test` ends. No axiom of its own.
-/
module

public import Mathri.Atan.F64.CR.GeoFn
public import Mathri.Atan.F64.Geo.Acos
import Mathri.Atan.F64.CR.GeoErr
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Abs
import Mathri.F64.SignBit
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The rows -/

/-- `n` rows from the row `r`, 8 words of `T` and 3 of 4 of `U` each. -/
def walk9 (f : ℕ → List ℕ → Bool) : ℕ → ℕ → List (BitVec 64) → List (BitVec 64) → Bool
  | 0, _, _, _ => true
  | n + 1, r, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: T, b0 :: b1 :: b2 :: _ :: U =>
    Row.forceWs [a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat,
      b0.toNat, b1.toNat, b2.toNat] (f r) && Poly.forceN (r + 1) fun r => walk9 f n r T U
  | _ + 1, _, _, _ => false

private theorem walk9_spec {f : ℕ → List ℕ → Bool} (n : ℕ) : ∀ {r : ℕ} {T U : List (BitVec 64)},
    walk9 f n r T U = true → ∀ i < n, f (r + i) (rowWs (cols9 T U) i) = true := by
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro r T U h i hi
    unfold walk9 at h
    split at h
    · omega
    · rename_i hm
      obtain rfl := Nat.succ.inj hm
      simp only [Row.forceWs_eq, Poly.forceN_eq, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        have := ih h.2 i (by omega)
        have e : ∀ a b : ℕ, a + (b + 1) = a + 1 + b := fun a b => by omega
        rw [e]
        refine Eq.trans (congrArg _ ?_) this
        have e1 : ∀ k, (i + 1) * 2 ^ 3 + k = i * 2 ^ 3 + k + 8 := fun k => by omega
        have e2 : ∀ k, (i + 1) * 2 ^ 2 + k = i * 2 ^ 2 + k + 4 := fun k => by omega
        simp only [rowWs, cols9, List.map_cons, List.map_nil, e1, e2]
        rfl
    · exact absurd h (by simp)

private theorem walk_drop {T : List (BitVec 64)} {m i k : ℕ} :
    (T.drop m).getD (i + k) 0 = T.getD (m + i + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- The check `f r ws` of the rows `2j` and `2j + 1`. -/
def pair9 (f : ℕ → List ℕ → Bool) (T U : List (BitVec 64)) (j : ℕ) : Bool :=
  walk9 f 2 (2 * j) (T.drop (16 * j)) (U.drop (8 * j))

theorem tabOK9 {A : Anch} {ok : ℕ → List ℕ → Bool} {T U : List (BitVec 64)}
    (hc : colsOK A.asn (cols9 T U) = true) (h : ∀ j < nR A.asn / 2, pair9 (onCell A.asn ok) T U j = true) :
    TabOKc A ok (cols9 T U) := by
  refine ⟨hc, fun r hr => (onCell_eq _ _ _ _).symm.trans ?_⟩
  have hr2 : r < 2 * (nR A.asn / 2) := hr.trans_eq (nR_two _)
  have := walk9_spec 2 (h (r / 2) (by omega)) (r % 2) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (r / 2) + r % 2 = r by omega] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [rowWs, cols9, List.map_cons, List.map_nil, walk_drop, Nat.reducePow]
  rw [show 16 * (r / 2) + r % 2 * 8 = r * 8 by omega, show 8 * (r / 2) + r % 2 * 4 = r * 4 by omega]

/-- `q` is within `3.1·2^-53` of what it stands for, relatively, and of ordinary size. -/
def qOK (q : SL.AV) : Bool := decide (q.p = 0) && decide (q.e * (10 * 2 ^ 53) ≤ 31 * q.l) && decide (q.m ≤ 2 ^ 276)

/-- What `asin` asks of a row. -/
def rowOK9 (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && decide (2 ^ 255 ≤ num 256 c0) &&
    decide ((rowB A p w (c0 :: cs) : ℤ) * 2 ^ 61 ≤ num 256 c0) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (2 ^ 256) 0 T mid9 ws with
      | some (L :: pl :: s :: _ :: q :: _) => qOK q && decide (L.m + L.e ≤ 2 ^ 256) &&
          decide (pl.e = 0) && decide (pl.p = 1) && decide ((pl.m : ℤ) * 2 ^ 51 ≤ num 256 c0) &&
          decide (s.e = 0) && decide (s.m ≤ 2 ^ 258)
      | _ => false)
  | _ => false

/-- What `acos` asks of a row. -/
def rowOK9c (A : Anch) (p : ℕ) (ws : List ℕ) : Bool :=
  match ws with
  | w :: c0 :: cs => wsOK A w (c0 :: cs) && decide (rowB A p w (c0 :: cs) * 5 ≤ 2 ^ 197) &&
    Poly.forceN (tM A p (num 64 w)) fun T => (match runAV (2 ^ 256) 0 T mid9c ws with
      | some (L :: g :: _ :: _ :: s :: _ :: _ :: _ :: q :: _) => qOK q && decide (L.m + L.e ≤ 2 ^ 256) &&
          decide (g.p = 0) && decide (g.e ≤ 2 ^ 156) && decide (g.m + g.e ≤ 2 ^ 206) &&
          decide (s.e = 0) && decide (s.m ≤ 2 ^ 258)
      | _ => false)
  | _ => false

/-! ## What the operations are -/

set_option maxRecDepth 8000 in
theorem run9 (w c0 : ℕ) (cs : List ℕ) (x : Binary64) (h : cs.length = 9) :
    let t := ExecFloat.Binary.fma x x (-SL.word w)
    let vs := SL.run ops9 ((w :: c0 :: cs).reverse.map SL.word ++ [x])
    let l := SL.run mid9 (start (w :: c0 :: cs) t x)
    vs = l ∧ l.getD 0 (SL.word 0) = ExecFloat.Binary.fma (x * t) (l.getD 4 (SL.word 0)) (l.getD 1 (SL.word 0)) ∧
      l.getD 3 (SL.word 0) = x * t := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [mid9, ops9, start, List.drop, SL.run, SL.Op.eval, SL.Arg.get, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

set_option maxRecDepth 8000 in
private theorem run9c (w c0 : ℕ) (cs : List ℕ) (x : Binary64) (h : cs.length = 9) :
    let t := ExecFloat.Binary.fma x x (-SL.word w)
    let vs := SL.run ops9c ((w :: c0 :: cs).reverse.map SL.word ++ [x])
    let l := SL.run mid9c (start (w :: c0 :: cs) t x)
    vs = l ∧ l.getD 0 (SL.word 0) = ExecFloat.Binary.fma (-(x * t)) (l.getD 8 (SL.word 0)) (l.getD 1 (SL.word 0)) ∧
      l.getD 7 (SL.word 0) = x * t := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [mid9c, ops9c, start, List.drop, SL.run, SL.Op.eval, SL.Arg.get, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]

theorem ideal9 (w c0 : ℕ) (cs : List ℕ) (x t : Binary64) (T : ℝ) (h : cs.length = 9) :
    let Is := SL.irun mid9 (start (w :: c0 :: cs) t x) (startI (w :: c0 :: cs) T (val x))
    let l := SL.run mid9 (start (w :: c0 :: cs) t x)
    Is.getD 4 0 = pv (cs.map fun c => val (SL.word c)) T ∧ Is.getD 2 0 = val (l.getD 2 (SL.word 0)) ∧
      Is.getD 1 0 = val x * val (SL.word c0) - val (l.getD 2 (SL.word 0)) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨?_, rfl, rfl⟩
    simp only [mid9, ops9, start, startI, List.drop, SL.irun, SL.Op.ideal, SL.Arg.ideal,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
    ring

private theorem ideal9c (w c0 : ℕ) (cs : List ℕ) (x t : Binary64) (T : ℝ) (h : cs.length = 9) :
    let Is := SL.irun mid9c (start (w :: c0 :: cs) t x) (startI (w :: c0 :: cs) T (val x))
    let l := SL.run mid9c (start (w :: c0 :: cs) t x)
    Is.getD 8 0 = pv (cs.map fun c => val (SL.word c)) T ∧ Is.getD 4 0 = val (l.getD 4 (SL.word 0)) ∧
      val (l.getD 4 (SL.word 0)) + Is.getD 1 0 = val (SL.word 0x3ff921fb54442d18) +
        val (SL.word 0x3c91a62633145c07) - val x * val (SL.word c0) := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _], _ =>
    refine ⟨?_, rfl, ?_⟩
    · simp only [mid9c, ops9c, start, startI, List.drop, SL.irun, SL.Op.ideal, SL.Arg.ideal,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
      ring
    · simp only [mid9c, ops9c, start, startI, List.drop, SL.irun, SL.run, SL.Op.ideal, SL.Arg.ideal,
        SL.Op.eval, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      ring

/-! ## The kernels -/

private theorem S256 : SL.S = 2 ^ 256 := SL.S_eq

/-- `q`, from its bounds. -/
theorem q_spec {ρ : ℝ} {a : SL.AV} {q : Binary64} {Q : ℝ} (h : qOK a = true) (H : a.Good ρ q Q) :
    Fin64 q ∧ |val q - Q| ≤ 31 / 10 / 9007199254740992 * |Q| ∧ |Q| ≤ 2 ^ 20 := by
  simp only [qOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, he⟩, hm⟩ := h
  obtain ⟨f, H⟩ := H
  have h1 := H.e; have h2 := H.l; have h3 := H.m
  rw [hp, pow_zero, mul_one, S256] at h1 h2 h3
  have he' : (a.e : ℝ) * (10 * 2 ^ 53) ≤ 31 * a.l := by exact_mod_cast he
  have hm' : (a.m : ℝ) ≤ 2 ^ 20 * 2 ^ 256 := by
    have : a.m ≤ 2 ^ 20 * 2 ^ 256 := hm.trans (by norm_num)
    exact_mod_cast this
  refine ⟨f, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    norm_num at h1 h2 he' ⊢; linarith only [h1, h2, he']
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 256)
    exact h3.trans hm'

/-- A bound of a value of any power of `ρ ≤ 1`. -/
theorem size_spec {ρ : ℝ} {a : SL.AV} {z : Binary64} {Z : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {n : ℕ}
    (h : a.m + a.e ≤ 2 ^ n) (H : a.Good ρ z Z) : Fin64 z ∧ |val z| * 2 ^ 256 ≤ 2 ^ n := by
  obtain ⟨f, H⟩ := H
  have a1 := H.e; have a2 := H.m
  rw [S256] at a1 a2
  have hr : ρ ^ a.p ≤ 1 := pow_le_one₀ h0 h1
  have k1 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) a.e)
  have k2 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) a.m)
  have h' : (a.m : ℝ) + a.e ≤ 2 ^ n := by exact_mod_cast h
  have t := abs_add_le (val z - Z) Z
  rw [sub_add_cancel] at t
  have t' := mul_le_mul_of_nonneg_right t (by positivity : (0 : ℝ) ≤ 2 ^ 256)
  exact ⟨f, by linarith only [t', a1, a2, k1, k2, h']⟩

theorem weak300 {x z : ℝ} (h : |x - z| ≤ u * |z| + η) :
    |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 300 := by
  have : η ≤ 1 / 2 ^ 300 := by unfold η; norm_num
  rw [u_eq] at h; linarith only [h, this]

/-- The words of a row as numbers. -/
private theorem c_val {A : Anch} {w : ℕ} {cs : List ℕ} (h : wsOK A w cs = true) (c : ℕ) (hc : c ∈ cs) :
    Fin64 (SL.word c) ∧ val (SL.word c) = (num 256 c : ℝ) / 2 ^ 256 := by
  simp only [wsOK, Bool.and_eq_true] at h
  exact num_val (List.all_eq_true.1 h.2 c hc)

private theorem num_mul {n : ℤ} {c : ℝ} (h : c = (n : ℝ) / 2 ^ 256) : (n : ℝ) = c * 2 ^ 256 := by
  rw [h]; field_simp

private theorem R_one {x : ℝ} (h : |x| ≤ 1) : |x| / 2 ^ 0 * 2 ^ 256 ≤ ((2 ^ 256 : ℕ) : ℝ) := by
  rw [pow_zero, div_one]; rw [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 ^ 256) h

/-- **The kernel of `asin`.** -/
theorem ker9 {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9 A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.run ops9 (inputs true (cols9 T U) x)
    let s := vs.getD 2 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧ 1 / 2 ^ 70 ≤ |val s| ∧
      |val s + val L - Real.arcsin (val x)| ≤
        611 / 100 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 60 * |val s| := by
  obtain ⟨p, w, ws, hlen, hrow, hi, -, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9] at h
      | _ :: _ => simp only [rowOK9, Bool.and_eq_true] at h; exact h.1.1.1)
    (by simp [cols9]) fx hx
  match ws, hlen, hrow, a2 with
  | [], h, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2 =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  obtain ⟨r1, r2, r3⟩ := run9 w c0 cs x hl9
  dsimp only at r1 r2 r3 ft et a1 a2 ⊢
  rw [hi, r1]
  set t := ExecFloat.Binary.fma x x (-SL.word w)
  set Tv := val x ^ 2 - val (SL.word w)
  simp only [rowOK9, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hws, hc0⟩, hB⟩, hrow⟩ := hrow
  have hv : val (SL.word c0) = (num 256 c0 : ℝ) / 2 ^ 256 := (c_val hws c0 (by simp)).2
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL apl as _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hq, hL⟩, hpe⟩, hpp⟩, hpm⟩, hse⟩, hsm⟩ := hrow
  have G := runAV_good hrun fx ft (by simpa using h1) (by simpa using h0) (R_one h1) a1 et
  rw [pow_zero, div_one] at G
  obtain ⟨i4, i2, i1⟩ := ideal9 w c0 cs x t Tv hl9
  have G4 := goods_at G (i := 4) rfl
  have G2 := goods_at G (i := 2) rfl
  have G1 := goods_at G (i := 1) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨G3, -⟩ := goods_at G (i := 3) rfl
  rw [i4] at G4
  rw [i2] at G2
  rw [i1] at G1
  set l := SL.run mid9 (start (w :: c0 :: cs) t x)
  have hρ0 := abs_nonneg (val x)
  obtain ⟨fq, eq, bQ⟩ := q_spec hq G4
  obtain ⟨fL, bL⟩ := size_spec hρ0 h1 hL G0
  obtain ⟨fs, bs⟩ := size_spec (n := 258) hρ0 h1 (by rw [hse]; exact hsm) G2
  obtain ⟨fpl, Hpl⟩ := G1
  have epl := Hpl.e
  have mpl := Hpl.m
  rw [hpe, Nat.cast_zero, zero_mul, S256] at epl
  rw [hpp, pow_one, S256] at mpl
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
  have hplb : |val pl| ≤ c * |val x| / 2 ^ 51 := by
    rw [hpl]
    have h2 : (apl.m : ℝ) * 2 ^ 51 ≤ c * 2 ^ 256 := by rw [← hc]; exact_mod_cast hpm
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
  have hs1 : c * |val x| ≤ |val s| + c * |val x| / 2 ^ 51 := by
    have := abs_add_le (val s) (val pl)
    rw [show val s + val pl = val x * c by rw [hpl]; ring, hxc] at this
    linarith only [this, hplb]
  -- the error of `L`
  have eL : |val L - (val (x * t) * val q + val pl)| ≤ u * |val (x * t) * val q + val pl| + η := by
    rw [r2] at fL ⊢
    rw [fma_val fL]; exact roundAt_err _
  have em : |val (x * t) - val x * val t| ≤ u * |val x * val t| + η := by
    rw [mul_val G3]; exact roundAt_err _
  have E := geo_real (h1.trans (by norm_num)) bQ (weak300 et) (weak300 em) eq (weak300 eL)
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
    linarith only [k, E, hB', hplb, hs1, hcx0, h0]

/-- **The kernel of `acos`.** -/
theorem ker9c {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9c A) (cols9 T U)) {x : Binary64} (fx : Fin64 x)
    (h1 : |val x| ≤ 1) (h0 : 1 / 2 ^ 60 ≤ |val x|) (hx : val x ^ 2 ≤ xMax true) :
    let vs := SL.run ops9c (inputs true (cols9 T U) x)
    let s := vs.getD 4 (SL.word 0)
    let L := vs.getD 0 (SL.word 0)
    Fin64 s ∧ Fin64 L ∧ |val s| ≤ 8 ∧ |val L| ≤ 1 ∧
      |val s + val L - Real.arccos (val x)| ≤
        611 / 100 / 9007199254740992 * |val L| + 9 / 10 / 2 ^ 61 := by
  obtain ⟨p, w, ws, hlen, hrow, hi, -, ft, et, a1, a2⟩ := row_facts hS ha hA hT
    (fun p w ws h => by
      match ws with
      | [] => simp [rowOK9c] at h
      | _ :: _ => simp only [rowOK9c, Bool.and_eq_true] at h; exact h.1.1)
    (by simp [cols9]) fx hx
  match ws, hlen, hrow, a2 with
  | [], h, _, _ => simp [cols9] at h
  | c0 :: cs, hlen, hrow, a2 =>
  have hl9 : cs.length = 9 := by simp [cols9] at hlen; omega
  obtain ⟨r1, r2, r3⟩ := run9c w c0 cs x hl9
  dsimp only at r1 r2 r3 ft et a1 a2 ⊢
  rw [hi, r1]
  set t := ExecFloat.Binary.fma x x (-SL.word w)
  set Tv := val x ^ 2 - val (SL.word w)
  simp only [rowOK9c, Poly.forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨-, hB⟩, hrow⟩ := hrow
  split at hrow
  case h_2 => exact absurd hrow (by simp)
  rename_i aL ag _ _ as _ _ _ aq rs hrun
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨hq, hL⟩, hgp⟩, hge⟩, hgm⟩, hse⟩, hsm⟩ := hrow
  have G := runAV_good hrun fx ft (by simpa using h1) (by simpa using h0) (R_one h1) a1 et
  rw [pow_zero, div_one] at G
  obtain ⟨i8, i4, i1⟩ := ideal9c w c0 cs x t Tv hl9
  have G8 := goods_at G (i := 8) rfl
  have G4 := goods_at G (i := 4) rfl
  have G1 := goods_at G (i := 1) rfl
  have G0 := goods_at G (i := 0) rfl
  obtain ⟨G7, -⟩ := goods_at G (i := 7) rfl
  rw [i8] at G8
  rw [i4] at G4
  set l := SL.run mid9c (start (w :: c0 :: cs) t x)
  have hρ0 := abs_nonneg (val x)
  obtain ⟨fq, eq, bQ⟩ := q_spec hq G8
  obtain ⟨fL, bL⟩ := size_spec hρ0 h1 hL G0
  obtain ⟨fs, bs⟩ := size_spec (n := 258) hρ0 h1 (by rw [hse]; exact hsm) G4
  obtain ⟨fg, bg⟩ := size_spec hρ0 h1 hgm G1
  have eg := G1.2.e
  rw [hgp, pow_zero, mul_one, S256] at eg
  set gi := (SL.irun mid9c (start (w :: c0 :: cs) t x) (startI (w :: c0 :: cs) Tv (val x))).getD 1 0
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
  -- the error of `L`
  have hm : val (-(x * t)) = -val (x * t) := val_neg G7
  have eL : |val L - (val (-(x * t)) * val q + val g)| ≤ u * |val (-(x * t)) * val q + val g| + η := by
    rw [r2] at fL ⊢
    rw [fma_val fL]; exact roundAt_err _
  have em : |val (-(x * t)) - -val x * val t| ≤ u * |-val x * val t| + η := by
    rw [hm, show -val (x * t) - -val x * val t = -(val (x * t) - val x * val t) by ring,
      show -val x * val t = -(val x * val t) by ring, abs_neg, abs_neg, mul_val G7]
    exact roundAt_err _
  have E := geo_real (by rw [abs_neg]; exact h1.trans (by norm_num)) bQ (weak300 et) (weak300 em) eq (weak300 eL)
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
    linarith only [k1, k2, k3, E, hB', hg, hgb, hpi]

/-! ## The test -/

theorem absW64_spec {a : Binary64} (fa : Fin64 a) : Fin64 (absW64 a) ∧ val (absW64 a) = |val a| := by
  have e : absW64 a = ExecFloat.Binary.abs a := by
    unfold absW64
    rw [toNat_and_mag64, sp64_bits, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]; exact ⟨abs_fin fa, val_abs fa⟩

theorem wK_spec : (Fin64 (d64 wK1) ∧ val (d64 wK1) = 725 / 100 / 9007199254740992) ∧
    (Fin64 (d64 wK0) ∧ val (d64 wK0) = 1 / 2 ^ 60) ∧ (Fin64 (d64 wK0c) ∧ val (d64 wK0c) = 1 / 2 ^ 61) := by
  have a := of_decodes (w := wK1) (q := 725 / 100 / 9007199254740992) (by decide +kernel)
  have b := of_decodes (w := wK0) (q := 1 / 2 ^ 60) (by decide +kernel)
  have c := of_decodes (w := wK0c) (q := 1 / 2 ^ 61) (by decide +kernel)
  exact ⟨⟨a.1, by rw [a.2]; norm_num⟩, ⟨b.1, by rw [b.2]; norm_num⟩, ⟨c.1, by rw [c.2]; norm_num⟩⟩

/-- What the test allows, near what it stands for. -/
private theorem tol_spec (co : Bool) {s L : Binary64} (fs : Fin64 s) (fL : Fin64 L) (hs : |val s| ≤ 8)
    (hL : |val L| ≤ 1) :
    let k := if co then (1 : ℝ) / 2 ^ 61 else |val s| / 2 ^ 60
    Fin64 (tolF co s L) ∧ |val (tolF co s L) - (725 / 100 / 9007199254740992 * |val L| + k)| ≤
      1 / 2 ^ 51 * (725 / 100 / 9007199254740992 * |val L| + k) + 1 / 2 ^ 298 := by
  obtain ⟨⟨f1, v1⟩, ⟨f0, v0⟩, ⟨fc, vc⟩⟩ := wK_spec
  obtain ⟨fa, va⟩ := absW64_spec fL
  obtain ⟨fb, vb⟩ := absW64_spec fs
  have l0 := abs_nonneg (val L)
  have s0 := abs_nonneg (val s)
  have b1 : |val (d64 wK1)| ≤ 1 := by rw [v1, abs_of_pos (by norm_num)]; norm_num
  have bL : |val (absW64 L)| ≤ 1 := by rw [va, abs_abs]; exact hL
  cases co
  · simp only [tolF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fm, em, bm⟩ := rn_mul fb f0 (A := 8) (B := 1) (by rw [vb, abs_abs]; exact hs)
      (by rw [v0, abs_of_pos (by norm_num)]; norm_num) (by norm_num)
    obtain ⟨ff, ef, -⟩ := rn_fma fa f1 fm bL b1 bm (by norm_num)
    replace em := weak300 em
    replace ef := weak300 ef
    refine ⟨ff, ?_⟩
    rw [vb, v0, show |val s| * (1 / 2 ^ 60) = |val s| / 2 ^ 60 by ring,
      abs_of_nonneg (by positivity : 0 ≤ |val s| / 2 ^ 60)] at em
    rw [va, v1] at ef
    generalize val (absW64 s * d64 wK0) = m at *
    obtain ⟨m1, m2⟩ := abs_le.1 em
    have k := abs_add_le (|val L| * (725 / 100 / 9007199254740992)) m
    rw [abs_of_nonneg (by positivity : 0 ≤ |val L| * (725 / 100 / 9007199254740992))] at k
    have k2 := abs_le_of_sub em
    rw [abs_of_nonneg (by positivity : 0 ≤ |val s| / 2 ^ 60)] at k2
    obtain ⟨g1, g2⟩ := abs_le.1 ef
    rw [abs_le]; constructor <;> linarith only [g1, g2, m1, m2, k, k2, l0, s0]
  · simp only [tolF, ↓reduceIte]
    obtain ⟨ff, ef, -⟩ := rn_fma fa f1 fc bL b1 (C := 1) (by rw [vc, abs_of_pos (by norm_num)]; norm_num)
      (by norm_num)
    replace ef := weak300 ef
    refine ⟨ff, ?_⟩
    rw [va, v1, vc, abs_of_nonneg (by positivity : 0 ≤ |val L| * (725 / 100 / 9007199254740992) + 1 / 2 ^ 61)] at ef
    obtain ⟨g1, g2⟩ := abs_le.1 ef
    rw [abs_le]; constructor <;> linarith only [g1, g2, l0]

/-- **An accepted result is the rounding of `f`**, given one for the others. -/
theorem try_spec (co : Bool) {s L z : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (hs0 : co = true ∨ 1 / 2 ^ 70 ≤ |val s|)
    (hE : |val s + val L - f| ≤ 611 / 100 / 9007199254740992 * |val L| +
      if co then 9 / 10 / 2 ^ 61 else 9 / 10 / 2 ^ 60 * |val s|)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt f) :
    Fin64 (tryF co s L z) ∧ val (tryF co s L z) = Model.roundAt fmt f := by
  obtain ⟨fe, ee⟩ := tol_spec co fs fL hs hL
  have l0 := abs_nonneg (val L)
  unfold tryF
  split_ifs with h
  · have hb := congrArg BitVec.toNat h
    rw [sp64_bits, sp64_bits] at hb
    obtain ⟨g1, g2⟩ := abs_le.1 ee
    cases co
    · simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hE g1 g2 hs0
      have he0 : 0 ≤ val (tolF false s L) := by linarith only [g1, l0, hs0]
      refine geo_test fs fL fe hs hL ?_ ?_ hb <;> rw [abs_of_nonneg he0]
      · linarith only [g2, hL, hs]
      · linarith only [hE, g1, g2, l0, hs0]
    · simp only [↓reduceIte] at hE g1 g2
      have he0 : 0 ≤ val (tolF true s L) := by linarith only [g1, l0]
      refine geo_test fs fL fe hs hL ?_ ?_ hb <;> rw [abs_of_nonneg he0]
      · linarith only [g2, hL]
      · linarith only [hE, g1, g2, l0]
  · exact hz

/-! ## The functions -/

/-- A function `quickShellF` around a kernel `K` and a slow path `z`, both correctly rounded. -/
theorem cr_shell {lo : BitVec 64} {Lo : ℝ} (l1 : 2 ^ 52 ≤ lo.toNat) (l2 : lo.toNat ≤ wHiS.toNat)
    (l3 : wordAbs lo.toNat = Lo) (l4 : 1 / 2 ^ 60 ≤ Lo) {f : ℝ → ℝ} {g K z : Binary64 → Binary64}
    (hg : ∀ x, g x = quickShellF lo wHiS (fun _ => K x) z x)
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → 1 / 2 ^ 60 ≤ |val x| → val x ^ 2 ≤ xMax true →
      Fin64 (K x) ∧ val (K x) = Model.roundAt fmt (f (val x)))
    (hs : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → Fin64 (z x) ∧ val (z x) = Model.roundAt fmt (f (val x))) :
    (∀ x : Binary64, Fin64 x → |val x| ≤ 1 → Fin64 (g x) ∧ val (g x) = Model.roundAt fmt (f (val x))) ∧
    ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| ≤ 1 ∧ val x ≠ 0) → g x = z x := by
  have hHi : wordAbs wHiS.toNat = 16351 / 16384 := by
    change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num
  have sh := fun x => quickShell_ge l1 l2 (by decide) l3 hHi (fun _ => K x) z x
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩ <;> rw [hg]
  · rcases sh x with ⟨-, a1, a2, e⟩ | e
    · rw [e]
      refine hk x fx h1 (l4.trans a1) ?_
      simp only [xMax, ↓reduceIte]
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) a2.le
      rw [← sq] at this; norm_num at this ⊢; linarith only [this]
    · rw [e]; exact hs x fx h1
  · refine (sh x).resolve_left fun h => hx ⟨h.1, ?_, fun h0 => ?_⟩
    · have := h.2.2.1; norm_num at this; linarith only [this]
    · have := l4.trans h.2.1; rw [h0, abs_zero] at this; norm_num at this

private theorem shell {co : Bool} {lo : BitVec 64} {T U : List (BitVec 64)} {slow : Fn1D} {cold name : String}
    {Lo : ℝ} (l1 : 2 ^ 52 ≤ lo.toNat) (l2 : lo.toNat ≤ wHiS.toNat) (l3 : wordAbs lo.toNat = Lo)
    (l4 : 1 / 2 ^ 60 ≤ Lo) {g : ℝ → ℝ}
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → 1 / 2 ^ 60 ≤ |val x| → val x ^ 2 ≤ xMax true →
      ∀ z : Binary64, Fin64 z ∧ val z = Model.roundAt fmt (g (val x)) →
      let vs := SL.run (if co then ops9c else ops9) (inputs true (cols9 T U) x)
      let y := tryF co (vs.getD (iS co) (SL.word 0)) (vs.getD 0 (SL.word 0)) z
      Fin64 y ∧ val y = Model.roundAt fmt (g (val x)))
    (hs : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 →
      Fin64 (slow.run x) ∧ val (slow.run x) = Model.roundAt fmt (g (val x))) :
    (∀ x : Binary64, Fin64 x → |val x| ≤ 1 → Fin64 ((crFn co lo wHiS T U slow cold name).run x) ∧
      val ((crFn co lo wHiS T U slow cold name).run x) = Model.roundAt fmt (g (val x))) ∧
    ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| ≤ 1 ∧ val x ≠ 0) →
      (crFn co lo wHiS T U slow cold name).run x = slow.run x := by
  have hHi : wordAbs wHiS.toNat = 16351 / 16384 := by
    change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num
  have sh := fun x => quickShell_ge l1 l2 (by decide) l3 hHi (fun _ =>
    tryF co ((SL.run (if co then ops9c else ops9) (inputs true (cols9 T U) x)).getD (iS co) (SL.word 0))
      ((SL.run (if co then ops9c else ops9) (inputs true (cols9 T U) x)).getD 0 (SL.word 0)) (slow.run x)) slow.run x
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_⟩ <;> rw [crFn_run] <;> unfold crF <;> dsimp only
  · rcases sh x with ⟨-, a1, a2, e⟩ | e
    · rw [e]
      refine hk x fx h1 (l4.trans a1) ?_ _ (hs x fx h1)
      simp only [xMax, ↓reduceIte]
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) a2.le
      rw [← sq] at this; norm_num at this ⊢; linarith only [this]
    · rw [e]; exact hs x fx h1
  · refine (sh x).resolve_left fun h => hx ⟨h.1, ?_, fun h0 => ?_⟩
    · have := h.2.2.1; norm_num at this; linarith only [this]
    · have := l4.trans h.2.1; rw [h0, abs_zero] at this; norm_num at this

/-- **`asin`**, given a correctly rounded slow path. -/
theorem crAsin_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9 A) (cols9 T U)) {slow : Fn1D}
    (hs : AsinSpec64CR slow.run) (cold name : String) :
    AsinSpec64CR (crFn false wLoS wHiS T U slow cold name).run := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨k1, k2⟩ := shell (co := false) (cold := cold) (name := name) (T := T) (U := U) (lo := wLoS)
    (Lo := 1 / 2 ^ 26) (by decide) (by decide)
    (by change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num) (by norm_num) (g := Real.arcsin)
    (fun x fx h1 h0 hx z hz => by
      obtain ⟨f1, f2, b1, b2, b3, e⟩ := ker9 hS ha hA hT fx h1 h0 hx
      exact try_spec false f1 f2 b1 b2 (.inr b3) (by simpa [iS] using e) hz) s1
  refine ⟨k1, fun x hx => ?_, fun x fx h0 => ?_⟩
  · rw [k2 x fun h => hx ⟨h.1, h.2.1⟩]; exact s2 x hx
  · rw [k2 x fun h => h.2.2 h0]; exact s3 x fx h0

/-- **`acos`**, given a correctly rounded slow path. -/
theorem crAcos_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {T U : List (BitVec 64)} (hT : TabOKc A (rowOK9c A) (cols9 T U)) {slow : Fn1D}
    (hs : AcosSpec64CR slow.run) (cold name : String) :
    AcosSpec64CR (crFn true wLoC wHiS T U slow cold name).run := by
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨k1, k2⟩ := shell (co := true) (cold := cold) (name := name) (T := T) (U := U) (lo := wLoC)
    (Lo := 1 / 2 ^ 55) (by decide) (by decide)
    (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) (by norm_num) (g := Real.arccos)
    (fun x fx h1 h0 hx z hz => by
      obtain ⟨f1, f2, b1, b2, e⟩ := ker9c hS ha hA hT fx h1 h0 hx
      exact try_spec true f1 f2 b1 b2 (.inl rfl) (by simpa [iS] using e) hz) s1
  refine ⟨k1, fun x hx => ?_⟩
  rw [k2 x fun h => hx ⟨h.1, h.2.1⟩]; exact s2 x hx

end Mathri.Atan.Geo
