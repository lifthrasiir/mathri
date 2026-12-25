/-
`atan` and `asin` on `x·S(x²)` (`Mathri.Atan.Geo.fn`), in two sizes, with FMA:

    t = fma(x, x, -w),  P = c_1 + c_2·t + … (Estrin's scheme),  fma(x, c_0, (x·t)·P)

* `ops8`, `cols8`: the coefficients to `c_8`, faithful (`p0`);
* `ops4`, `cols4`: to `c_4`, for the lower tiers.

`S(w)` is `c_0` up to about `2^-63`, so that `x·c_0` and the last sum round once, together, and the
other term is below a sixteenth of it. `atan_spec`, `asin_spec`: a table that passes the check of its
rows gives a whole function, with a slow path for the other inputs. No axiom.
-/
module

public import Mathri.Atan.F64.Geo.Check
public import Mathri.Atan.F64.Geo.Red
public import Mathri.Atan.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Real.Atan
import Mathri.Real.ArcTiny
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.ArcGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The operations -/

def ops8 : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4, c5, c6, c7, c8] {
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
  r := m * q;
  y := fma(x, c0, r); }

def ops4 : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4] {
  t := fma(x, x, -w);
  t2 := t * t;
  d := fma(t, c4, c3);
  e := fma(t, c2, c1);
  q := fma(t2, d, e);
  m := x * t;
  r := m * q;
  y := fma(x, c0, r); }

/-- The operations between `t` and the last. -/
def mid8 : List SL.Op := (ops8.drop 1).take 11
def mid4 : List SL.Op := (ops4.drop 1).take 6

/-- The columns: 8 words of a row in one table, 2 in another. -/
def cols8 (T U : List (BitVec 64)) : List Col :=
  [(T, 3, 0), (T, 3, 1), (T, 3, 2), (T, 3, 3), (T, 3, 4), (T, 3, 5), (T, 3, 6), (T, 3, 7), (U, 1, 0), (U, 1, 1)]
def cols4 (T U : List (BitVec 64)) : List Col :=
  [(T, 2, 0), (T, 2, 1), (T, 2, 2), (T, 2, 3), (U, 1, 0), (U, 1, 1)]

/-! ## The row that is read -/

/-- The words of the row `r`. -/
def rowWs (cs : List Col) (r : ℕ) : List ℕ := cs.map fun c => (c.1.getD (r * 2 ^ c.2.1 + c.2.2) 0).toNat

/-! The checks walk through the tables once: an index into a long list is slow for the kernel. -/

/-- `f r ws` on `n` rows from the row `r`, 8 words of `T` and 2 of `U` each, evaluated first. -/
def walk8 (f : ℕ → List ℕ → Bool) : ℕ → ℕ → List (BitVec 64) → List (BitVec 64) → Bool
  | 0, _, _, _ => true
  | n + 1, r, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: T, b0 :: b1 :: U =>
    Row.forceWs [a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat,
      b0.toNat, b1.toNat] (f r) && Poly.forceN (r + 1) fun r => walk8 f n r T U
  | _ + 1, _, _, _ => false

/-- The same with 4 words of `T`. -/
def walk4 (f : ℕ → List ℕ → Bool) : ℕ → ℕ → List (BitVec 64) → List (BitVec 64) → Bool
  | 0, _, _, _ => true
  | n + 1, r, a0 :: a1 :: a2 :: a3 :: T, b0 :: b1 :: U =>
    Row.forceWs [a0.toNat, a1.toNat, a2.toNat, a3.toNat, b0.toNat, b1.toNat] (f r) &&
      Poly.forceN (r + 1) fun r => walk4 f n r T U
  | _ + 1, _, _, _ => false

private theorem walk8_spec {f : ℕ → List ℕ → Bool} (n : ℕ) : ∀ {r : ℕ} {T U : List (BitVec 64)},
    walk8 f n r T U = true → ∀ i < n, f (r + i) (rowWs (cols8 T U) i) = true := by
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro r T U h i hi
    unfold walk8 at h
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
        have e2 : ∀ k, (i + 1) * 2 ^ 1 + k = i * 2 ^ 1 + k + 2 := fun k => by omega
        simp only [rowWs, cols8, List.map_cons, List.map_nil, e1, e2]
        rfl
    · exact absurd h (by simp)

private theorem walk4_spec {f : ℕ → List ℕ → Bool} (n : ℕ) : ∀ {r : ℕ} {T U : List (BitVec 64)},
    walk4 f n r T U = true → ∀ i < n, f (r + i) (rowWs (cols4 T U) i) = true := by
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro r T U h i hi
    unfold walk4 at h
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
        have e1 : ∀ k, (i + 1) * 2 ^ 2 + k = i * 2 ^ 2 + k + 4 := fun k => by omega
        have e2 : ∀ k, (i + 1) * 2 ^ 1 + k = i * 2 ^ 1 + k + 2 := fun k => by omega
        simp only [rowWs, cols4, List.map_cons, List.map_nil, e1, e2]
        rfl
    · exact absurd h (by simp)

private theorem walk_drop {T : List (BitVec 64)} {m i k : ℕ} : (T.drop m).getD (i + k) 0 = T.getD (m + i + k) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- The check `f r ws` of the rows `2j` and `2j + 1`: with more rows for each theorem the kernel's
time grows faster than their number. -/
def pair (k : ℕ) (f : ℕ → List ℕ → Bool) (T U : List (BitVec 64)) (j : ℕ) : Bool :=
  if k = 8 then walk8 f 2 (2 * j) (T.drop (16 * j)) (U.drop (4 * j))
  else walk4 f 2 (2 * j) (T.drop (8 * j)) (U.drop (4 * j))

theorem pairs8 {n : ℕ} {f : ℕ → List ℕ → Bool} {T U : List (BitVec 64)}
    (h : ∀ j < n, pair 8 f T U j = true) (r : ℕ) (hr : r < 2 * n) : f r (rowWs (cols8 T U) r) = true := by
  have := walk8_spec 2 (by have := h (r / 2) (by omega); rwa [pair, ite_eq_left rfl] at this)
    (r % 2) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (r / 2) + r % 2 = r by omega] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [rowWs, cols8, List.map_cons, List.map_nil, walk_drop, Nat.reducePow]
  rw [show 16 * (r / 2) + r % 2 * 8 = r * 8 by omega, show 4 * (r / 2) + r % 2 * 2 = r * 2 by omega]

theorem pairs4 {n : ℕ} {f : ℕ → List ℕ → Bool} {T U : List (BitVec 64)}
    (h : ∀ j < n, pair 4 f T U j = true) (r : ℕ) (hr : r < 2 * n) : f r (rowWs (cols4 T U) r) = true := by
  have := walk4_spec 2 (by have := h (r / 2) (by omega); rwa [pair, ite_eq_right (by norm_num)] at this)
    (r % 2) (Nat.mod_lt _ (by norm_num))
  rw [show 2 * (r / 2) + r % 2 = r by omega] at this
  refine Eq.trans (congrArg _ ?_) this
  simp only [rowWs, cols4, List.map_cons, List.map_nil, walk_drop, Nat.reducePow]
  rw [show 8 * (r / 2) + r % 2 * 4 = r * 4 by omega, show 4 * (r / 2) + r % 2 * 2 = r * 2 by omega]

/-- The cell of a row. -/
def cellOf (asn : Bool) (r : ℕ) : ℕ := if asn then (111 + 128 - r) % 128 else (r + 16) % 256

theorem cellOf_rowOf (asn : Bool) {p : ℕ} (hp : p < nR asn) :
    rowOf asn p < nR asn ∧ cellOf asn (rowOf asn p) = p := by
  unfold nR at *; unfold rowOf cellOf
  cases asn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega

/-- A check of the row `r` that takes its cell. -/
def onCell (asn : Bool) (ok : ℕ → List ℕ → Bool) (r : ℕ) (ws : List ℕ) : Bool :=
  Poly.forceN (cellOf asn r) fun p => ok p ws

theorem onCell_eq (asn : Bool) (ok : ℕ → List ℕ → Bool) (r : ℕ) (ws : List ℕ) :
    onCell asn ok r ws = ok (cellOf asn r) ws := Poly.forceN_eq _ _

/-- `nR` rows of `2^k` words. -/
def colsOK (asn : Bool) (cs : List Col) : Bool :=
  cs.all fun c => decide (c.1.length = nR asn * 2 ^ c.2.1) && decide (c.2.2 < 2 ^ c.2.1) && decide (c.2.1 ≤ 3)

theorem col_at {N : ℕ} (hN : N ≤ 256) {c : Col} (h1 : c.1.length = N * 2 ^ c.2.1) (h2 : c.2.2 < 2 ^ c.2.1) (h3 : c.2.1 ≤ 3)
    {j : BitVec 32} (hj : j.toNat < N) :
    c.at j = SL.word (c.1.getD (j.toNat * 2 ^ c.2.1 + c.2.2) 0).toNat := by
  unfold Col.at
  have hp : 2 ^ c.2.1 ≤ 8 := by
    calc 2 ^ c.2.1 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
      _ = 8 := by norm_num
  have hle : j.toNat * 2 ^ c.2.1 + c.2.2 < N * 2 ^ c.2.1 := by
    calc j.toNat * 2 ^ c.2.1 + c.2.2 < j.toNat * 2 ^ c.2.1 + 2 ^ c.2.1 := by omega
      _ = (j.toNat + 1) * 2 ^ c.2.1 := by ring
      _ ≤ N * 2 ^ c.2.1 := Nat.mul_le_mul_right _ (by omega)
  have hle2 : N * 2 ^ c.2.1 ≤ 2048 :=
    (Nat.mul_le_mul hN hp).trans (by norm_num)
  have e : ((j <<< c.2.1) ||| BitVec.ofNat 32 c.2.2).toNat = j.toNat * 2 ^ c.2.1 + c.2.2 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.2.2 < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h2]
  rw [e, h1, Nat.mod_eq_of_lt hle]

/-- The kernel starts from the row of the cell. -/
theorem inputs_eq {asn : Bool} {cs : List Col} (hc : colsOK asn cs = true) {x : Binary64} {p : ℕ}
    (hr : (rowJ asn (uF asn x)).toNat = rowOf asn p) :
    inputs asn cs x = (rowWs cs (rowOf asn p)).reverse.map SL.word ++ [x] := by
  unfold inputs rowWs
  congr 1
  rw [← List.map_reverse, ← List.map_reverse, List.map_map]
  refine List.map_congr_left fun c hc' => ?_
  have := List.all_eq_true.1 hc c (List.mem_reverse.1 hc')
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [col_at (by unfold nR; split_ifs <;> norm_num) this.1.1 this.1.2 this.2
    (by rw [hr]; unfold rowOf nR; split_ifs <;> omega), hr]
  rfl

/-- Every row passes. -/
def TabOK (A : Anch) (k : ℕ) (mid : List SL.Op) (D : ℕ) (cs : List Col) : Prop :=
  colsOK A.asn cs = true ∧ ∀ r < nR A.asn, rowOK A k mid D (cellOf A.asn r) (rowWs cs r) = true

theorem nR_two (asn : Bool) : nR asn = 2 * (nR asn / 2) := by cases asn <;> rfl

/-- The two sizes, from their checks by pairs of rows. -/
theorem tabOK8 {A : Anch} {k D : ℕ} {mid : List SL.Op} {T U : List (BitVec 64)}
    (hc : colsOK A.asn (cols8 T U) = true)
    (h : ∀ j < nR A.asn / 2, pair 8 (onCell A.asn (rowOK A k mid D)) T U j = true) :
    TabOK A k mid D (cols8 T U) := ⟨hc, fun r hr => (onCell_eq _ _ _ _).symm.trans (pairs8 h r (hr.trans_eq (nR_two _)))⟩

theorem tabOK4 {A : Anch} {k D : ℕ} {mid : List SL.Op} {T U : List (BitVec 64)}
    (hc : colsOK A.asn (cols4 T U) = true)
    (h : ∀ j < nR A.asn / 2, pair 4 (onCell A.asn (rowOK A k mid D)) T U j = true) :
    TabOK A k mid D (cols4 T U) := ⟨hc, fun r hr => (onCell_eq _ _ _ _).symm.trans (pairs4 h r (hr.trans_eq (nR_two _)))⟩

/-! ## The kernel -/

/-- What the kernel gives: `y = fma(x, c, L)`. -/
def Near (D : ℕ) (f : ℝ) (x y : Binary64) : Prop :=
  ∃ c L : Binary64, y = ExecFloat.Binary.fma x c L ∧ Fin64 c ∧ Fin64 L ∧ 0 < val c ∧ val c ≤ 2 ∧
    |val L| ≤ (1 / 16 + 1 / D) * (val c * |val x|) ∧
    |val x * val c + val L - f| ≤ 1 / D * (val c * |val x|)

/-- What the operations are: `t`, `mid` and the last. -/
structure OpsOK (os mid : List SL.Op) (cs : List Col) : Prop where
  run : ∀ (ws : List ℕ) (x : Binary64), ws.length = cs.length → SL.run os (ws.reverse.map SL.word ++ [x]) =
    (let t := ExecFloat.Binary.fma x x (-SL.word (ws.getD 0 0))
     let l := SL.run mid (start ws t x)
     ExecFloat.Binary.fma x (SL.word (ws.getD 1 0)) (l.getD 0 (SL.word 0)) :: l)
  ideal : ∀ (w c0 : ℕ) (ws : List ℕ) (x t : Binary64) (T : ℝ), ws.length + 2 = cs.length →
    (SL.irun mid (start (w :: c0 :: ws) t x) (startI (w :: c0 :: ws) T (val x))).getD 0 0 =
      val x * (T * pv (ws.map fun c => val (SL.word c)) T)

theorem ops8_ok (T U : List (BitVec 64)) : OpsOK ops8 mid8 (cols8 T U) where
  run ws x h := by
    match ws, h with
    | [_, _, _, _, _, _, _, _, _, _], _ => rfl
  ideal w c0 ws x t T h := by
    match ws, h with
    | [_, _, _, _, _, _, _, _], _ =>
      simp only [mid8, ops8, start, startI, List.drop, List.take, SL.irun, SL.Op.ideal, SL.Arg.ideal,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
      ring

theorem ops4_ok (T U : List (BitVec 64)) : OpsOK ops4 mid4 (cols4 T U) where
  run ws x h := by
    match ws, h with
    | [_, _, _, _, _, _], _ => rfl
  ideal w c0 ws x t T h := by
    match ws, h with
    | [_, _, _, _], _ =>
      simp only [mid4, ops4, start, startI, List.drop, List.take, SL.irun, SL.Op.ideal, SL.Arg.ideal,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pv]
      ring

/-- **The kernel** is close to the function. -/
theorem ker_spec {A : Anch} (hS : Std A) (hA : ∀ p < A.N, A.ok p = true) {k D : ℕ}
    {os mid : List SL.Op} {cs : List Col} (ho : OpsOK os mid cs) (hl : 2 ≤ cs.length)
    (hT : TabOK A k mid D cs) (hD : 0 < D) {x : Binary64} (fx : Fin64 x) (h1 : |val x| ≤ 2 ^ k)
    (h0 : 1 / 2 ^ 60 ≤ |val x| / 2 ^ k) (hx : val x ^ 2 ≤ xMax A.asn) :
    Near D (F A.asn (val x)) x (ker A.asn cs os x) := by
  obtain ⟨p, hp, hW, hr⟩ := red_spec hS fx hx
  obtain ⟨r1, r2⟩ := cellOf_rowOf A.asn (hS.N ▸ hp)
  have hrow := hT.2 _ r1
  rw [r2] at hrow
  have hlen : (rowWs cs (rowOf A.asn p)).length = cs.length := by simp [rowWs]
  unfold ker
  rw [inputs_eq hT.1 hr, ho.run _ _ hlen]
  generalize rowWs cs (rowOf A.asn p) = ws at hrow hlen
  match ws, hlen, hrow with
  | [], h, _ => simp at h; omega
  | [_], h, _ => simp at h; omega
  | w :: c0 :: cw, hlen, hrow =>
    have hws : wsOK A w (c0 :: cw) = true := by
      have := hrow
      simp only [rowOK, Bool.and_eq_true] at this
      exact this.1.1.1
    obtain ⟨fw, hwb⟩ := (ws_spec hA hS.le hp hws hW).1
    have hx256 : val x ^ 2 ≤ 65535 := hx.trans (by unfold xMax; split_ifs <;> norm_num)
    obtain ⟨ft, et⟩ := red_t fx (hx256.trans (by norm_num)) fw hwb
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := rowOK_spec hA hS.le hp hD hrow fx ft
      (fun T => ho.ideal w c0 cw x _ T (by simpa using hlen)) h1 h0 hW et
    exact ⟨_, _, rfl, g1, g2, g3, g4, g5, g6⟩

/-! ## The last rounding -/

private theorem near_real {D : ℕ} (hD : 2 ^ 20 ≤ D) {c X L f : ℝ} (hc : 0 < c) (hX : 0 ≤ X)
    (h1 : |L| ≤ (1 / 16 + 1 / D) * (c * X)) {x : ℝ} (hx : |x| = X)
    (h2 : |x * c + L - f| ≤ 1 / D * (c * X)) :
    c * X ≤ 1067 / 1000 * |f| ∧ |x * c + L| ≤ 9 / 8 * (c * X) := by
  have hD0 : (2 ^ 20 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) hD0
  have ha : 0 ≤ c * X := mul_nonneg hc.le hX
  have k := mul_le_mul_of_nonneg_right hD1 ha
  have e : |x * c| = c * X := by rw [abs_mul, hx, abs_of_pos hc, mul_comm]
  have t1 := abs_add_le (x * c + L) (-L)
  rw [add_neg_cancel_right, abs_neg, e] at t1
  have t2 := abs_add_le (x * c + L - f) f
  rw [sub_add_cancel] at t2
  have t3 := abs_add_le (x * c) L
  rw [e] at t3
  constructor <;> linarith only [t1, t2, t3, h1, h2, k, ha]

private theorem near_fin {c L x : Binary64} (fx : Fin64 x) (fc : Fin64 c) (fL : Fin64 L)
    (h2 : val c ≤ 2) (hx : |val x| ≤ 256)
    (h : |val x * val c + val L| ≤ 9 / 8 * (val c * |val x|)) :
    Fin64 (ExecFloat.Binary.fma x c L) := by
  refine fma_fin fx fc fL (h.trans ?_)
  have := mul_le_mul h2 hx (abs_nonneg _) (by norm_num)
  have h3 : (1024 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    calc (1024 : ℝ) = 2 ^ (10 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  linarith only [this, h3]

/-- A kernel within `2^-54/1.125` ends faithful. -/
theorem Near.faithful {D : ℕ} (hD : 9 * 2 ^ 51 ≤ D) {f : ℝ} {x y : Binary64} (h : Near D f x y)
    (fx : Fin64 x) (hx : |val x| ≤ 256) : Fin64 y ∧ |val y - f| ≤ ulp f := by
  obtain ⟨c, L, rfl, fc, fL, h0, h2, h3, h4⟩ := h
  obtain ⟨a1, a2⟩ := near_real (le_trans (by norm_num) hD) h0 (abs_nonneg _) h3 rfl h4
  have ff := near_fin fx fc fL h2 hx a2
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  refine Mathri.F64.faithful (h4.trans ?_)
  have hD0 : (9 * 2 ^ 51 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) / D ≤ 1 / (9 * 2 ^ 51) := one_div_le_one_div_of_le (by positivity) hD0
  have k := mul_le_mul_of_nonneg_right hD1 (mul_nonneg h0.le (abs_nonneg (val x)))
  have g := ulp_ge f
  rw [zpow_neg] at g
  norm_num at g k ⊢
  linarith only [g, k, a1, abs_nonneg f]

/-- A kernel within `2^p` ulp but for the last rounding. -/
theorem Near.within {D : ℕ} (hD : 2 ^ 20 ≤ D) {p : ℕ}
    (hp : 1067 / 1000 * (2 ^ 53 / (D : ℝ)) + 2 ≤ 2 ^ p) {f : ℝ} {x y : Binary64} (h : Near D f x y)
    (fx : Fin64 x) (hx : |val x| ≤ 256) (hf : 1 / 2 ^ 100 ≤ |f|) :
    Fin64 y ∧ |val y - f| ≤ 2 ^ (p : ℤ) * ulp f := by
  obtain ⟨c, L, rfl, fc, fL, h0, h2, h3, h4⟩ := h
  obtain ⟨a1, a2⟩ := near_real hD h0 (abs_nonneg _) h3 rfl h4
  have ff := near_fin fx fc fL h2 hx a2
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  have e := roundAt_err (val x * val c + val L)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 160 := by
    unfold η; norm_num
  rw [hu] at e
  have hD0 : (0 : ℝ) < D := by
    have : 0 < D := lt_of_lt_of_le (by norm_num) hD
    exact_mod_cast this
  have g := ulp_ge f
  rw [zpow_neg, show ((2 : ℝ) ^ (53 : ℤ))⁻¹ = 1 / 2 ^ 53 by norm_num] at g
  have k1 : 1 / (D : ℝ) * (val c * |val x|) ≤ 1 / D * (1067 / 1000 * |f|) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have k2 := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53 * |f|)
  have k3 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 2 ^ p)
  have e3 : (1067 / 1000 * (2 ^ 53 / (D : ℝ)) + 2) * (1 / 2 ^ 53 * |f|) =
      1 / D * (1067 / 1000 * |f|) + 2 / 2 ^ 53 * |f| := by field_simp
  rw [e3] at k2
  rw [zpow_natCast]
  have t := abs_add_le (Model.roundAt fmt (val x * val c + val L) - (val x * val c + val L))
    (val x * val c + val L - f)
  rw [sub_add_sub_cancel] at t
  linarith only [t, e, h4, k1, k2, k3, a1, a2, hη, hf]

/-! ## The functions -/

/-- What an end of the programs has to give. -/
def EndOK (p : ℤ) (D : ℕ) : Prop := ∀ {f : ℝ} {x y : Binary64}, Near D f x y → Fin64 x →
  |val x| ≤ 256 → 1 / 2 ^ 100 ≤ |f| → Fin64 y ∧ |val y - f| ≤ 2 ^ p * ulp f

theorem end_p0 {D : ℕ} (hD : 9 * 2 ^ 51 ≤ D) : EndOK 0 D := fun h fx hx _ => by
  rw [zpow_zero, one_mul]; exact h.faithful hD fx hx

theorem end_pn {D p : ℕ} (hD : 2 ^ 20 ≤ D) (hp : 1067 / 1000 * (2 ^ 53 / (D : ℝ)) + 2 ≤ 2 ^ p) :
    EndOK p D := fun h fx hx hf => h.within hD hp fx hx hf

private theorem ulp_weaken {p : ℤ} (hp : 0 ≤ p) {z f : ℝ} (h : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f) :
    |z - f| ≤ 2 ^ p * ulp f :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
    ((two_zpow_pos _).le.trans (ulp64_ge_min f)))

/-- `2^-27`, `255`, `2^-26` and `0x3fefef8000000000`, just below `1 - 2^-9`. -/
def wLoT : BitVec 64 := 0x3e40000000000000#64
def wHiT : BitVec 64 := 0x406fe00000000000#64
def wLoS : BitVec 64 := 0x3e50000000000000#64
def wHiS : BitVec 64 := 0x3fefef8000000000#64

/-- `|x|/2 ≤ |arctan x|` or so, far from 0. -/
theorem atan_big {x : ℝ} (h : 1 / 2 ^ 27 ≤ |x|) : 1 / 2 ^ 100 ≤ |Real.arctan x| := by
  have h1 : 1 / 2 ^ 28 ≤ Real.arctan |x| :=
    (le_trans (by norm_num) (Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 27) (by norm_num))).trans
      (Real.arctan_mono h)
  have h2 : |Real.arctan x| = Real.arctan |x| := by
    rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, abs_of_nonneg (Real.arctan_nonneg.2 h0)]
    · rw [e, Real.arctan_neg, abs_of_neg (Real.arctan_lt_zero.2 h0)]
  rw [h2]; exact le_trans (by norm_num) h1

/-- What `outF` returns. -/
theorem outF_eq {lo : BitVec 64} (h1 : 2 ^ 52 ≤ lo.toNat) (h2 : lo.toNat < 2047 * 2 ^ 52)
    (e : Exp [.f64] .f64) (slow : Fn1D) (x : Binary64) :
    (Fin64 x ∧ |val x| < wordAbs lo.toNat ∧ outF lo e slow x = e.eval (.cons x .nil)) ∨
      outF lo e slow x = slow.run x := by
  unfold outF
  split_ifs with h
  · rw [word64_abs_toNat] at h
    have hw := Mathri.F64.toNatBits_lt64 x
    have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
    exact .inl ⟨hf, (word_cmp hf h1).1 h, rfl⟩
  · exact .inr rfl

theorem abs_le_arcsin {x : ℝ} (h1 : |x| ≤ 1) : |x| ≤ |Real.arcsin x| := by
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ Real.arcsin y := fun y h0 h1 => by
    have := Real.sin_le (Real.arcsin_nonneg.2 h0)
    rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this
  rcases abs_cases x with ⟨e, h0⟩ | ⟨e, h0⟩
  · rw [e]; exact (key x h0 (e ▸ h1)).trans (le_abs_self _)
  · have := key (-x) (by linarith only [h0]) (e ▸ h1)
    rw [Real.arcsin_neg] at this
    rw [e]; exact this.trans (neg_le_abs _)

/-- A function close to the identity at 0 rounds to `x` for a small `x`. -/
private theorem tiny_id {f t : ℝ} (ht : |t| < 1 / 2 ^ 27 ∨ |t| < 1 / 2 ^ 26 ∧ |t| ≤ |f|)
    (h : |f - t| ≤ |t| ^ 3 / 2) :
    |t - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have g := ulp_ge f
  rw [zpow_neg] at g
  have h0 := abs_nonneg t
  have h2 := abs_sub_abs_le_abs_sub t f
  rw [abs_sub_comm] at h
  rw [zpow_zero, one_mul]
  have k : ∀ b : ℝ, |t| < b → |t| ^ 3 ≤ |t| * (b * b) := fun b hb => by
    rw [pow_succ', pow_two]
    exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self h0 hb.le) h0
  rcases ht with ht | ⟨ht, hf⟩
  · have h1 := k _ ht
    norm_num at g h1 ⊢
    linarith only [g, h, h1, h2, h0]
  · have h1 := k _ ht
    norm_num at g h1 ⊢
    linarith only [g, h, h1, hf]

private theorem wa_loT : wordAbs wLoT.toNat = 1 / 2 ^ 27 := by
  change wordAbs 0x3e40000000000000 = _; unfold wordAbs; norm_num
private theorem wa_loS : wordAbs wLoS.toNat = 1 / 2 ^ 26 := by
  change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num

/-- `arctan x` rounds to `x` for a small `x`. -/
private theorem tiny_atan {slow : Fn1D} (hs : AtanSpec64 slow.run 0) :
    AtanSpec64 (outF wLoT (v# 0) slow) 0 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  have ho := fun x => outF_eq (lo := wLoT) (by decide) (by decide) (v# 0) slow x
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · rcases ho x with ⟨-, h, e⟩ | e
    · rw [wa_loT] at h
      rw [e]
      exact ⟨fx, tiny_id (.inl h) (Mathri.Real.arctan_sub_le (h.trans (by norm_num)))⟩
    · rw [e]; exact s1 x fx
  · rw [(ho x).resolve_left fun h => absurd h.1 (sp64_nan_not_fin hx)]; exact s2 x hx
  · rw [(ho _).resolve_left fun h => absurd h.1 (by decide)]; exact s3
  · rw [(ho _).resolve_left fun h => absurd h.1 (by decide)]; exact s4
  · rcases ho x with ⟨-, -, e⟩ | e
    · exact e
    · rw [e]; exact s5 x fx h0

private theorem tiny_asin {slow : Fn1D} (hs : AsinSpec64 slow.run 0) :
    AsinSpec64 (outF wLoS (v# 0) slow) 0 := by
  obtain ⟨s1, s2, s3⟩ := hs
  have ho := fun x => outF_eq (lo := wLoS) (by decide) (by decide) (v# 0) slow x
  refine ⟨fun x fx hx1 => ?_, fun x hx => ?_, fun x fx h0 => ?_⟩
  · rcases ho x with ⟨-, h, e⟩ | e
    · rw [wa_loS] at h
      rw [e]
      exact ⟨fx, tiny_id (.inr ⟨h, abs_le_arcsin hx1⟩) (Mathri.Real.arcsin_sub_le (h.trans (by norm_num)))⟩
    · rw [e]; exact s1 x fx hx1
  · rw [(ho x).resolve_left fun h => hx ⟨h.1, by
      have := h.2.1; rw [wa_loS] at this; norm_num at this; linarith only [this]⟩]; exact s2 x hx
  · rcases ho x with ⟨-, -, e⟩ | e
    · exact e
    · rw [e]; exact s3 x fx h0

/-- **`atan` around a kernel** within `2^p` ulp, with a faithful slow path. -/
theorem atan_shell {K g : Binary64 → Binary64} {slow : Fn1D}
    (hr : ∀ x, g x = quickShellF wLoT wHiT K (outF wLoT (v# 0) slow) x) {p : ℤ} (hp : 0 ≤ p)
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 2 ^ 8 → 1 / 2 ^ 60 ≤ |val x| / 2 ^ 8 → val x ^ 2 ≤ xMax false →
      1 / 2 ^ 100 ≤ |Real.arctan (val x)| →
      Fin64 (K x) ∧ |val (K x) - Real.arctan (val x)| ≤ 2 ^ p * ulp (Real.arctan (val x)))
    (hs : AtanSpec64 slow.run 0) : AtanSpec64 g p := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := tiny_atan hs
  have sh := fun x => quickShell_ge (lo := wLoT) (hi := wHiT) (Lo := 1 / 2 ^ 27) (Hi := 255)
    (by decide) (by decide) (by decide)
    (by change wordAbs 0x3e40000000000000 = _; unfold wordAbs; norm_num)
    (by change wordAbs 0x406fe00000000000 = _; unfold wordAbs; norm_num) K (outF wLoT (v# 0) slow) x
  have hslow : ∀ x : Binary64, (Fin64 x → val x = 0) → g x = outF wLoT (v# 0) slow x := by
    intro x hx
    rw [hr]
    refine (sh x).resolve_left fun h => ?_
    have := h.2.1
    rw [hx h.1, abs_zero] at this
    norm_num at this
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · rw [hr]
    rcases sh x with ⟨-, h1, h2, e⟩ | e
    · rw [e]
      exact hk x fx (by norm_num; linarith only [h2]) (by norm_num at h1 ⊢; linarith only [h1]) (by
          simp only [xMax, Bool.false_eq_true, ↓reduceIte]
          rw [← sq_abs]
          have := mul_self_le_mul_self (abs_nonneg _) h2.le
          rw [← sq] at this; norm_num at this ⊢; linarith only [this]) (atan_big h1)
    · rw [e]; exact ⟨(s1 x fx).1, ulp_weaken hp (s1 x fx).2⟩
  · rw [hslow x fun f => absurd f (sp64_nan_not_fin hx)]; exact s2 x hx
  · rw [hslow _ fun f => absurd f (by decide)]; exact s3
  · rw [hslow _ fun f => absurd f (by decide)]; exact s4
  · rw [hslow x fun _ => h0]; exact s5 x fx h0

/-- **`atan`**: a table that passes, with a faithful slow path. -/
theorem atan_spec {A : Anch} (hS : Std A) (ha : A.asn = false) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {p : ℤ} (hp : 0 ≤ p) (he : EndOK p D) (hD : 0 < D) {os mid : List SL.Op} {cs : List Col}
    (ho : OpsOK os mid cs) (hl : 2 ≤ cs.length) (hT : TabOK A 8 mid D cs) {slow : Fn1D}
    (hs : AtanSpec64 slow.run 0) (cold name : String) :
    AtanSpec64 (fn wLoT wHiT false cs os (v# 0) slow cold name).run p :=
  atan_shell (fun x => fn_run wLoT wHiT false cs os (v# 0) slow cold name x) hp (fun x fx h1 h0 hx hf => by
    have k := ker_spec hS hA ho hl hT hD fx h1 h0 (by rwa [ha])
    rw [ha] at k
    simp only [F, Bool.false_eq_true, ↓reduceIte] at k
    exact he k fx (h1.trans (by norm_num)) hf) hs

theorem asin_big {x : ℝ} (h : 1 / 2 ^ 26 ≤ |x|) (h1 : |x| ≤ 1) : 1 / 2 ^ 100 ≤ |Real.arcsin x| :=
  le_trans (le_trans (by norm_num) h) (abs_le_arcsin h1)

/-- **`asin` around a kernel** within `2^p` ulp, with a faithful slow path. -/
theorem asin_shell {K g : Binary64 → Binary64} {slow : Fn1D}
    (hr : ∀ x, g x = quickShellF wLoS wHiS K (outF wLoS (v# 0) slow) x) {p : ℤ} (hp : 0 ≤ p)
    (hk : ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → 1 / 2 ^ 60 ≤ |val x| → val x ^ 2 ≤ xMax true →
      1 / 2 ^ 100 ≤ |Real.arcsin (val x)| →
      Fin64 (K x) ∧ |val (K x) - Real.arcsin (val x)| ≤ 2 ^ p * ulp (Real.arcsin (val x)))
    (hs : AsinSpec64 slow.run 0) : AsinSpec64 g p := by
  obtain ⟨s1, s2, s3⟩ := tiny_asin hs
  have hHi : wordAbs wHiS.toNat = 16351 / 16384 := by
    change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num
  have sh := fun x => quickShell_ge (lo := wLoS) (hi := wHiS) (Lo := 1 / 2 ^ 26)
    (Hi := 16351 / 16384) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num) hHi K (outF wLoS (v# 0) slow) x
  refine ⟨fun x fx h1 => ?_, fun x hx => ?_, fun x fx h0 => ?_⟩
  · rw [hr]
    rcases sh x with ⟨-, h1, h2, e⟩ | e
    · rw [e]
      exact hk x fx (by norm_num at h2 ⊢; linarith only [h2]) (by norm_num at h1 ⊢; linarith only [h1]) (by
          simp only [xMax, ↓reduceIte]
          rw [← sq_abs]
          have := mul_self_le_mul_self (abs_nonneg _) h2.le
          rw [← sq] at this; norm_num at this ⊢; linarith only [this])
        (asin_big h1 (by linarith only [h2]))
    · rw [e]; exact ⟨(s1 x fx h1).1, ulp_weaken hp (s1 x fx h1).2⟩
  · rw [hr, (sh x).resolve_left fun h => hx ⟨h.1, by
      have := h.2.2.1; norm_num at this; linarith only [this]⟩]
    exact s2 x hx
  · rw [hr, (sh x).resolve_left fun h => by
      have := h.2.1; rw [h0, abs_zero] at this; norm_num at this]
    exact s3 x fx h0

/-- **`asin`**: a table that passes, with a faithful slow path. -/
theorem asin_spec {A : Anch} (hS : Std A) (ha : A.asn = true) (hA : ∀ p < A.N, A.ok p = true)
    {D : ℕ} {p : ℤ} (hp : 0 ≤ p) (he : EndOK p D) (hD : 0 < D) {os mid : List SL.Op} {cs : List Col}
    (ho : OpsOK os mid cs) (hl : 2 ≤ cs.length) (hT : TabOK A 0 mid D cs) {slow : Fn1D}
    (hs : AsinSpec64 slow.run 0) (cold name : String) :
    AsinSpec64 (fn wLoS wHiS true cs os (v# 0) slow cold name).run p :=
  asin_shell (fun x => fn_run wLoS wHiS true cs os (v# 0) slow cold name x) hp (fun x fx h1 h0 hx hf => by
    have k := ker_spec hS hA ho hl hT hD fx (by simpa using h1) (by simpa using h0) (by rwa [ha])
    rw [ha] at k
    simp only [F, ↓reduceIte] at k
    exact he k fx (h1.trans (by norm_num)) hf) hs

end Mathri.Atan.Geo
