/-
The kernel of the first stage of `erf_cr` and `erfc_cr` with FMA (docs/erf.md): for
`F = κ + σ·erf (c + z)`, `c = j/16`, `|z| ≤ 1/32`, `σ = ±1`, with `zs = σ·z`,

    s + e = h0 + p,   p + pe = zs·c1h                      exact
    l = z·zs·q(z) + (e + (pe + (zs·c1l + h1)))              q of degree 7

`h0 + h1 ≈ κ + σ·erf c`, `c1h + c1l ≈ erf' c`. `Mathri.IR.SL` bounds the rounding errors by
computation (`rowKerOK`), and `ker_close` leaves the polynomial `zs·(c1h + c1l) + z·zs·q(z)`.
-/
module

public import Mathri.IR.SL.Bound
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

/-- The inputs, the latest first: `ws` are `c1h, c1l, k0, …, k7, h0, h1`. -/
def rowIn (ws : List Nat) (z zs : Binary64) : List Binary64 := zs :: z :: ws.reverse.map SL.word

/-- The values `5` and `0` after the operations. -/
def kerOf (ops : List SL.Op) (xs : List Binary64) : Binary64 × Binary64 :=
  ((SL.run ops xs).getD 5 (SL.word 0), (SL.run ops xs).getD 0 (SL.word 0))

/-- `s` and `l`. -/
def rowKer (ws : List Nat) (z zs : Binary64) : Binary64 × Binary64 := kerOf rowOps (rowIn ws z zs)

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

/-- **The kernel** against its polynomial. -/
theorem ker_close {c : SL.Cfg} {ρ : ℝ} (ok : c.Ok ρ) {za zsa : SL.AV} {ws : List Nat}
    {p Er Lm : Nat} (hl : ws.length = 12) (hk : rowKerOK c za zsa ws p Er Lm = true)
    {z zs : Binary64} (hz : za.Good ρ z (val z)) (hzs : zsa.Good ρ zs (val zs)) :
    Fin64 (rowKer ws z zs).1 ∧ Fin64 (rowKer ws z zs).2 ∧
      |val (rowKer ws z zs).1 + val (rowKer ws z zs).2 -
        (wv (ws.getD 10 0) + wv (ws.getD 11 0) + rowP ws (val z) (val zs))| ≤ Er * ρ ^ p / 2 ^ 256 ∧
      |val (rowKer ws z zs).2| ≤ Lm * ρ ^ p / 2 ^ 256 :=
  kerOf_close ok hk hz hzs (row_ideal hl z zs)

end Mathri.Erf
