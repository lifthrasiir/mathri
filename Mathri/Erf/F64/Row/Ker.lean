/-
The kernel of the rows of the binary64 `erf` and `erfc` (docs/erf.md): for
`F = κ + σ·erf (c + z)`, `c = j/16`, `|z| ≤ 1/32`, `σ = ±1`, with `zs = σ·z`,

    s + e = h0 + p,   p + pe = zs·c1h                      exact
    l = z·zs·q(z) + (e + (pe + (zs·c1l + h1)))              q of degree 7

`h0 + h1 ≈ κ + σ·erf c`, `c1h + c1l ≈ erf' c`. `Mathri.IR.SL` bounds the rounding errors by
computation (`rowKerOK`), and `ker_close` leaves the polynomial `zs·(c1h + c1l) + z·zs·q(z)`.

Without FMA (`rowOpsN`) each `x·y + w` is a product and a sum, and `pe` is Dekker's (`Mathri.F64.dkP`), an input
of the list as `p` is. `rowKerF` chooses by a flag, and `kerF_close` serves both.
-/
module

public import Mathri.IR.SL.Bound
public import Mathri.F64.TwoProd
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The kernel. -/
def rowOps : List SL.Op := sl% [c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1, z, zs] {
  z2 := z * z;
  z4 := z2 * z2;
  zz := z * zs;
  a3 := fma(z, k7, k6);
  a2 := fma(z, k5, k4);
  a1 := fma(z, k3, k2);
  a0 := fma(z, k1, k0);
  b1 := fma(z2, a3, a2);
  b0 := fma(z2, a1, a0);
  q := fma(z4, b1, b0);
  (p, pe) := zs * c1h;
  (s, e) := h0 + p;
  t := fma(zs, c1l, h1);
  t2 := pe + t;
  t3 := e + t2;
  l := fma(zz, q, t3); }

/-- The kernel without FMA, on `p` and `pe` as well. -/
def rowOpsN : List SL.Op := sl% [c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1, z, zs, p, pe] {
  z2 := z * z;
  z4 := z2 * z2;
  zz := z * zs;
  m3 := z * k7;
  a3 := m3 + k6;
  m2 := z * k5;
  a2 := m2 + k4;
  m1 := z * k3;
  a1 := m1 + k2;
  m0 := z * k1;
  a0 := m0 + k0;
  n1 := z2 * a3;
  b1 := n1 + a2;
  n0 := z2 * a1;
  b0 := n0 + a0;
  mq := z4 * b1;
  q := mq + b0;
  mt := zs * c1l;
  t := mt + h1;
  t2 := pe + t;
  ml := zz * q;
  (s, e) := h0 + p;
  t3 := e + t2;
  l := ml + t3; }

/-- The inputs, the latest first: `ws` are `c1h, c1l, k0, …, k7, h0, h1`. -/
def rowIn (ws : List Nat) (z zs : Binary64) : List Binary64 := zs :: z :: ws.reverse.map SL.word

/-- The values `5` and `0` after the operations. -/
def kerOf (ops : List SL.Op) (xs : List Binary64) : Binary64 × Binary64 :=
  ((SL.run ops xs).getD 5 (SL.word 0), (SL.run ops xs).getD 0 (SL.word 0))

/-- `s` and `l`. -/
def rowKer (ws : List Nat) (z zs : Binary64) : Binary64 × Binary64 := kerOf rowOps (rowIn ws z zs)

/-- The inputs of `rowOpsN`: `pe`, `p` and those of `rowOps`. -/
def rowInN (ws : List Nat) (z zs : Binary64) : List Binary64 :=
  dkP zs (SL.word (ws.getD 0 0)) (zs * SL.word (ws.getD 0 0)) :: zs * SL.word (ws.getD 0 0) :: rowIn ws z zs

/-- `s` and `l` without FMA. -/
def rowKerN (ws : List Nat) (z zs : Binary64) : Binary64 × Binary64 :=
  ((SL.run rowOpsN (rowInN ws z zs)).getD 3 (SL.word 0), (SL.run rowOpsN (rowInN ws z zs)).getD 0 (SL.word 0))

/-- `s` and `l`, with FMA or without. -/
def rowKerF (f : Bool) (ws : List Nat) (z zs : Binary64) : Binary64 × Binary64 :=
  if f then rowKer ws z zs else rowKerN ws z zs

/-- The value of a word. -/
noncomputable def wv (w : Nat) : ℝ := val (SL.word w)

/-- The polynomial that the kernel stands for, without `h0 + h1`. -/
noncomputable def rowP (ws : List Nat) (z zs : ℝ) : ℝ :=
  zs * (wv (ws.getD 0 0) + wv (ws.getD 1 0)) + z * zs *
    (wv (ws.getD 2 0) + z * (wv (ws.getD 3 0) + z * (wv (ws.getD 4 0) + z * (wv (ws.getD 5 0) +
      z * (wv (ws.getD 6 0) + z * (wv (ws.getD 7 0) + z * (wv (ws.getD 8 0) + z * wv (ws.getD 9 0))))))))

private theorem row_irun (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z zs : Binary64)
    (Z Zs : ℝ) :
    (SL.irun rowOps (rowIn [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs)
      (Zs :: Z :: [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
      Z * Zs * (Z * Z * (Z * Z) * (Z * Z * (Z * wv w9 + wv w8) + (Z * wv w7 + wv w6)) +
        (Z * Z * (Z * wv w5 + wv w4) + (Z * wv w3 + wv w2))) +
      (wv w10 + val (zs * SL.word w0) - val (SL.word w10 + zs * SL.word w0) +
        (Zs * wv w0 - val (zs * SL.word w0) + (Zs * wv w1 + wv w11))) := rfl

private theorem row_s (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z zs : Binary64) :
    (rowKer [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs).1 =
      SL.word w10 + zs * SL.word w0 := rfl

private theorem row_ideal {ws : List Nat} (hl : ws.length = 12) (z zs : Binary64) :
    val (rowKer ws z zs).1 +
      (SL.irun rowOps (rowIn ws z zs) (val zs :: val z :: ws.reverse.map wv)).getD 0 0 =
      wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    rw [row_s]
    refine (congrArg _ (row_irun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 z zs (val z) (val zs))).trans ?_
    simp only [rowP, List.getD_cons_zero, List.getD_cons_succ]
    ring

private theorem rowN_irun (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z zs : Binary64)
    (Z Zs P E : ℝ) :
    (SL.irun rowOpsN (rowInN [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs)
      (E :: P :: Zs :: Z :: [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0].map wv)).getD 0 0 =
      Z * Zs * (Z * Z * (Z * Z) * (Z * Z * (Z * wv w9 + wv w8) + (Z * wv w7 + wv w6)) +
        (Z * Z * (Z * wv w5 + wv w4) + (Z * wv w3 + wv w2))) +
      (wv w10 + P - val (SL.word w10 + zs * SL.word w0) + (E + (Zs * wv w1 + wv w11))) := rfl

private theorem rowN_s (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : Nat) (z zs : Binary64) :
    (rowKerN [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] z zs).1 =
      SL.word w10 + zs * SL.word w0 := rfl

private theorem rowN_ideal {ws : List Nat} (hl : ws.length = 12) (z zs : Binary64) :
    val (rowKerN ws z zs).1 +
      (SL.irun rowOpsN (rowInN ws z zs) ((val zs * wv (ws.getD 0 0) - val (zs * SL.word (ws.getD 0 0))) ::
        val (zs * SL.word (ws.getD 0 0)) :: val zs :: val z :: ws.reverse.map wv)).getD 0 0 =
      wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ =>
    rw [rowN_s]
    refine (congrArg _ (rowN_irun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 z zs (val z) (val zs) _ _)).trans ?_
    simp only [rowP, List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- The bounds of the rounding errors: `|l - l*| ≤ Er·ρ^p` and `|l| ≤ Lm·ρ^p`, in units of
`2^-256`. -/
def kerOK (ops : List SL.Op) (c : SL.Cfg) (za zsa : SL.AV) (ws : List Nat) (p Er Lm : Nat) : Bool :=
  match ws.reverse.mapM SL.cst with
  | none => false
  | some as => match SL.absRun c ops (zsa :: za :: as) with
    | some (l :: _ :: _ :: _ :: _ :: _ :: _) => decide (l.p = p ∧ l.e ≤ Er ∧ l.m + l.e ≤ Lm)
    | _ => false

/-- `kerOK` for the kernel. -/
def rowKerOK (c : SL.Cfg) (za zsa : SL.AV) (ws : List Nat) (p Er Lm : Nat) : Bool :=
  kerOK rowOps c za zsa ws p Er Lm

/-- The bounds of one value of a list. -/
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

/-- The check's reading of the bounds, for any operations. -/
private theorem kerOf_close {ops : List SL.Op} {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {za zsa : SL.AV}
    {ws : List Nat} {p Er Lm : Nat} (hk : kerOK ops c za zsa ws p Er Lm = true)
    {z zs : Binary64} (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) {T : ℝ}
    (hid : val (kerOf ops (rowIn ws z zs)).1 +
      (SL.irun ops (rowIn ws z zs) (val zs :: val z :: ws.reverse.map wv)).getD 0 0 = T) :
    Fin64 (kerOf ops (rowIn ws z zs)).1 ∧ Fin64 (kerOf ops (rowIn ws z zs)).2 ∧
      |val (kerOf ops (rowIn ws z zs)).1 + val (kerOf ops (rowIn ws z zs)).2 - T| ≤
        Er * ρ ^ p / 2 ^ 256 ∧
      |val (kerOf ops (rowIn ws z zs)).2| ≤ Lm * ρ ^ p / 2 ^ 256 := by
  unfold kerOK at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i l a1 a2 a3 a4 a5 rest hrs
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hp, he, hm⟩ := hk
  have hG := SL.absRun_good ok ops (as := zsa :: za :: as) (xs := rowIn ws z zs)
    (Xs := val zs :: val z :: ws.reverse.map wv) ⟨hzs, hz, goods_cst has⟩ hrs
  have g0 := goods_get hG (i := 0) rfl
  have g5 := goods_get hG (i := 5) rfl
  have hρ := pow_nonneg ok.nonneg p
  have hS : SL.S = 2 ^ 256 := SL.S_eq
  refine ⟨g5.1, g0.1, ?_, ?_⟩
  · rw [← hid, le_div_iff₀ (by positivity), ← hS, add_sub_add_left_eq_sub]
    have := g0.2.e
    rw [hp] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hρ)
  · rw [le_div_iff₀ (by positivity), ← hS]
    have := g0.2.val_le
    rw [hp] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hρ)

/-- The kernel with FMA against its polynomial. -/
private theorem ker_close {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {za zsa : SL.AV} {ws : List Nat}
    {p Er Lm : Nat} (hl : ws.length = 12) (hk : rowKerOK c za zsa ws p Er Lm = true)
    {z zs : Binary64} (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) :
    Fin64 (rowKer ws z zs).1 ∧ Fin64 (rowKer ws z zs).2 ∧
      |val (rowKer ws z zs).1 + val (rowKer ws z zs).2 -
        (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs))| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val (rowKer ws z zs).2| ≤ Lm * ρ ^ p / 2 ^ 256 :=
  kerOf_close ok hk hz hzs (row_ideal hl z zs)

/-! ## Without FMA -/

/-- `kerOK` for the kernel without FMA: the bounds of `p` and `pe` are those of `Op.prod2`, but for Dekker's
error, below one unit. -/
def rowKerOKN (c : SL.Cfg) (za zsa : SL.AV) (ws : List Nat) (p Er Lm : Nat) : Bool :=
  match ws.reverse.mapM SL.cst with
  | none => false
  | some as => match (SL.Arg.v 13).av (zsa :: za :: as), (SL.Op.prod2 (.v 0) (.v 13)).av c (zsa :: za :: as) with
    | some a0, some [ape, ap] =>
      decide (a0.p = 0 ∧ a0.m + a0.e ≤ 2 ^ 260 ∧ ape.p ≤ 1) &&
        match SL.absRun c rowOpsN ({ ape with e := ape.e + 1, g := 1074 } :: ap :: zsa :: za :: as) with
        | some (l :: _ :: _ :: _ :: _) => decide (l.p = p ∧ l.e ≤ Er ∧ l.m + l.e ≤ Lm)
        | _ => false
    | _, _ => false

/-- The checks of both forms. -/
def rowKerOK2 (c : SL.Cfg) (za zsa : SL.AV) (ws : List Nat) (p Er Lm : Nat) : Bool :=
  rowKerOK c za zsa ws p Er Lm && rowKerOKN c za zsa ws p Er Lm

private theorem word_at (ws : List Nat) (hl : ws.length = 12) (z zs : Binary64) :
    (rowIn ws z zs).getD 13 (SL.word 0) = SL.word (ws.getD 0 0) ∧
      (val zs :: val z :: ws.reverse.map wv).getD 13 0 = wv (ws.getD 0 0) := by
  match ws, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11], _ => exact ⟨rfl, rfl⟩

private theorem kerN_close {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) (hρ : 1 / 2 ^ 44 ≤ ρ) {za zsa : SL.AV}
    {ws : List Nat} {p Er Lm : Nat} (hl : ws.length = 12) (hk : rowKerOKN c za zsa ws p Er Lm = true)
    {z zs : Binary64} (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) (h1 : |val zs| ≤ 1) :
    Fin64 (rowKerN ws z zs).1 ∧ Fin64 (rowKerN ws z zs).2 ∧
      |val (rowKerN ws z zs).1 + val (rowKerN ws z zs).2 -
        (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs))| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val (rowKerN ws z zs).2| ≤ Lm * ρ ^ p / 2 ^ 256 := by
  obtain ⟨wa, wb⟩ := word_at ws hl z zs
  have hS : SL.S = 2 ^ 256 := SL.S_eq
  unfold rowKerOKN at hk
  split at hk
  · exact absurd hk Bool.false_ne_true
  rename_i as has
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i a0 ape ap h0 hp2
  rw [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨q0, q1, q2⟩, hk⟩ := hk
  split at hk
  swap
  · exact absurd hk Bool.false_ne_true
  rename_i l a1 a2 a3 rest hrs
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hp, he, hm⟩ := hk
  have G : SL.Goods ρ (zsa :: za :: as) (rowIn ws z zs) (val zs :: val z :: ws.reverse.map wv) :=
    ⟨hzs, hz, goods_cst has⟩
  -- the product
  have gc := goods_get G (i := 13) h0
  rw [wa, wb] at gc
  have hc : |wv (ws.getD 0 0)| ≤ 16 := by
    have k := gc.2.val_le
    rw [q0, pow_zero, mul_one, hS] at k
    have k2 : ((a0.m : ℝ) + a0.e) ≤ 2 ^ 260 := by exact_mod_cast q1
    have k3 := k.trans k2
    refine le_of_mul_le_mul_right (k3.trans (le_of_eq (by norm_num))) (show (0 : ℝ) < 2 ^ 256 by positivity)
  obtain ⟨gpe, gp, -⟩ := SL.op_good ok G (.prod2 (.v 0) (.v 13)) hp2
  change ape.Good ρ _ ((val zs :: val z :: ws.reverse.map wv).getD 0 0 * (val zs :: val z :: ws.reverse.map wv).getD 13 0 -
    val ((rowIn ws z zs).getD 0 (SL.word 0) * (rowIn ws z zs).getD 13 (SL.word 0))) at gpe
  change ap.Good ρ ((rowIn ws z zs).getD 0 (SL.word 0) * (rowIn ws z zs).getD 13 (SL.word 0))
    (val ((rowIn ws z zs).getD 0 (SL.word 0) * (rowIn ws z zs).getD 13 (SL.word 0))) at gp
  rw [wa, wb, show (val zs :: val z :: ws.reverse.map wv).getD 0 0 = val zs from rfl,
    show (rowIn ws z zs).getD 0 (SL.word 0) = zs from rfl] at gpe
  rw [wa, show (rowIn ws z zs).getD 0 (SL.word 0) = zs from rfl] at gp
  have b64 : (16 : ℝ) ≤ 2 ^ (64 : ℤ) := by norm_num
  obtain ⟨-, fd, ed⟩ := dkP_near hzs.1 gc.1 (h1.trans (by linarith only [b64])) (hc.trans b64) (by
    rw [abs_mul]
    refine (mul_le_mul h1 hc (abs_nonneg _) zero_le_one).trans (by norm_num))
  have hpow : 1 / 2 ^ 44 ≤ ρ ^ ape.p := by
    rcases (by omega : ape.p = 0 ∨ ape.p = 1) with h | h <;> rw [h]
    · rw [pow_zero]; norm_num
    · rwa [pow_one]
  have gd : ({ ape with e := ape.e + 1, g := 1074 } : SL.AV).Good ρ
      (dkP zs (SL.word (ws.getD 0 0)) (zs * SL.word (ws.getD 0 0)))
      (val zs * wv (ws.getD 0 0) - val (zs * SL.word (ws.getD 0 0))) := by
    refine ⟨fd, gpe.2.m, gpe.2.l, ?_, fun h => absurd h (lt_irrefl _)⟩
    dsimp only
    rw [hS]
    have k1 := mul_le_mul_of_nonneg_right ed (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    have k2 : 0 ≤ (ape.e : ℝ) * ρ ^ ape.p := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ok.nonneg _)
    push_cast
    rw [add_mul, one_mul]
    refine k1.trans ?_
    rw [show (1 : ℝ) / 2 ^ 300 * 2 ^ 256 = 1 / 2 ^ 44 by norm_num]
    linarith only [hpow, k2]
  have hG := SL.absRun_good ok rowOpsN (as := _ :: _ :: zsa :: za :: as) (xs := rowInN ws z zs)
    (Xs := _ :: _ :: val zs :: val z :: ws.reverse.map wv) ⟨gd, gp, G⟩ hrs
  have g0 := goods_get hG (i := 0) rfl
  have g3 := goods_get hG (i := 3) rfl
  have hρ' := pow_nonneg ok.nonneg p
  refine ⟨g3.1, g0.1, ?_, ?_⟩
  · rw [← rowN_ideal hl z zs, le_div_iff₀ (by positivity), ← hS, add_sub_add_left_eq_sub]
    have := g0.2.e
    rw [hp] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hρ')
  · rw [le_div_iff₀ (by positivity), ← hS]
    have := g0.2.val_le
    rw [hp] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hρ')

/-- **The kernel, with FMA or without**, against its polynomial. -/
theorem kerF_close (f : Bool) {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) (hρ : 1 / 2 ^ 44 ≤ ρ) {za zsa : SL.AV}
    {ws : List Nat} {p Er Lm : Nat} (hl : ws.length = 12) (hk : rowKerOK2 c za zsa ws p Er Lm = true)
    {z zs : Binary64} (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) (h1 : |val zs| ≤ 1) :
    Fin64 (rowKerF f ws z zs).1 ∧ Fin64 (rowKerF f ws z zs).2 ∧
      |val (rowKerF f ws z zs).1 + val (rowKerF f ws z zs).2 -
        (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs))| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val (rowKerF f ws z zs).2| ≤ Lm * ρ ^ p / 2 ^ 256 := by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 hk
  cases f
  · exact kerN_close ok hρ hl k2 hz hzs h1
  · exact ker_close ok hl k1 hz hzs

end Mathri.Erf
