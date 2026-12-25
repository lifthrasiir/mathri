/-
The kernel of `tanh` on its table without FMA: `Mathri.Sinh.tqKerIR` with each `fma(a, b, c)` as `a·b + c`,
for `1/16 ≤ |x| < 20`. The products that round on their own are small against the sums they enter,
but for `A·r`, which is most of `l`: `Ts + l` is within `2.7·2^-53·|l| + 2^-100` of `tanh x` below 4
(`tqVN`; with FMA `1.45·2^-53·|l| + 2^-101`), and `11·2^-64` for `2^-100` from 4 up (`tqVBN`).

The real estimates of the kernel with FMA serve: `tq_shift` moves the values into their hypotheses, and
`l` by at most `2^-53·|A·r|·(1.1 + 1.01·|g|)`.
-/
module

public import Mathri.Sinh.F64.NoFma.TanhKerFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.CR.TanhQuickBErr
import Mathri.Sinh.F64.CR.TanhQuickErr
import Mathri.Sinh.F64.CR.TanhQuickRed
import Mathri.Sinh.F64.NoFma.TanhQuot
import Mathri.Sinh.F64.NoFma.TanhQuotB

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## Into the estimates with FMA -/

private theorem clamp {a t D η : ℝ} (h0 : 0 ≤ D) (h1 : 0 ≤ η) (h : |a - t| ≤ D + η) :
    ∃ a' : ℝ, |a' - t| ≤ D ∧ |a - a'| ≤ η := by
  obtain ⟨p, q⟩ := abs_le.1 h
  rcases le_total a (t - D) with c | c
  · exact ⟨t - D, by rw [show t - D - t = -D by ring, abs_neg, abs_of_nonneg h0], by
      rw [abs_le]; constructor <;> linarith only [p, c, h1]⟩
  · rcases le_total a (t + D) with d | d
    · exact ⟨a, by rw [abs_le]; constructor <;> linarith only [c, d], by rw [sub_self, abs_zero]; exact h1⟩
    · exact ⟨t + D, by rw [show t + D - t = D by ring, abs_of_nonneg h0], by
        rw [abs_le]; constructor <;> linarith only [q, d, h1]⟩

/-- `z = RN(X)`, `p = RN(z·g)`, `j = RN(p + i)` and `l = RN(z + j)` moved to what an FMA in `j` and `l`
allows, for a `g` a little further from `G`. -/
private theorem tq_shift {X z g G p i j l a : ℝ} (ha : 0 ≤ a) (hg : |g| ≤ 1 / 2)
    (ez : |z - X| ≤ e₅₃ * |X| + 1 / 2 ^ 200) (eg : |g - G| ≤ a + e₅₃ / 20)
    (ep : |p - z * g| ≤ e₅₃ * |z * g| + 1 / 2 ^ 200) (ej : |j - (p + i)| ≤ e₅₃ * |p + i| + 1 / 2 ^ 200)
    (el : |l - (z + j)| ≤ e₅₃ * |z + j| + 1 / 2 ^ 200) :
    ∃ g' j' l' : ℝ, |g' - G| ≤ a ∧ |j' - (z * g' + i)| ≤ e₅₃ * |z * g' + i| + 1 / 2 ^ 200 ∧
      |l' - (X + j')| ≤ e₅₃ * |X + j'| + 1 / 2 ^ 200 ∧
      |l - l'| ≤ e₅₃ * (11 / 10 * |X| + 101 / 100 * (|X| * |g|)) + 1 / 2 ^ 190 := by
  have hX0 := abs_nonneg X
  have hXg := mul_nonneg hX0 (abs_nonneg g)
  obtain ⟨g', g1, g2⟩ := clamp ha (by norm_num) eg
  have hz := abs_le_of_sub ez
  have hzg : |z * g| ≤ 1001 / 1000 * (|X| * |g|) + 1 / 2 ^ 200 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hz (abs_nonneg g)
    norm_num at this ⊢; linarith only [this, hXg, hg]
  have hzd : |z * (g - g')| ≤ 1001 / 1000 * |X| * (e₅₃ / 20) + 1 / 2 ^ 200 := by
    have := pm (show |z| ≤ 1001 / 1000 * |X| + 1 / 2 ^ 200 by norm_num at hz ⊢; linarith only [hz, hX0]) g2
    norm_num [-abs_mul] at this ⊢; linarith only [this]
  -- `p + i` against `z·g' + i`
  have d1 : |(p + i) - (z * g' + i)| ≤ e₅₃ * (1002 / 1000 * (|X| * |g|) + 51 / 1000 * |X|) + 1 / 2 ^ 197 := by
    rw [show (p + i) - (z * g' + i) = (p - z * g) + z * (g - g') by ring]
    have := abs_add_le (p - z * g) (z * (g - g'))
    norm_num [-abs_mul] at ep hzg hzd ⊢; linarith only [this, ep, hzg, hzd, hX0, hXg]
  set D1 := e₅₃ * (1002 / 1000 * (|X| * |g|) + 51 / 1000 * |X|) + 1 / 2 ^ 197 with hD1
  have hD10 : 0 ≤ D1 := by positivity
  obtain ⟨j', j1, j2⟩ := clamp (a := j) (t := z * g' + i) (D := e₅₃ * |z * g' + i| + 1 / 2 ^ 200)
    (η := 1001 / 1000 * D1) (by positivity) (by positivity) (by
      have t1 := abs_add_le (j - (p + i)) ((p + i) - (z * g' + i))
      rw [sub_add_sub_cancel] at t1
      have t2 := abs_le_of_sub d1
      norm_num [-abs_mul] at ej ⊢; linarith only [t1, t2, ej, d1, hD10])
  -- `z + j` against `X + j'`
  have d2 : |(z + j) - (X + j')| ≤ e₅₃ * |X| + 1 / 2 ^ 200 + 1001 / 1000 * D1 := by
    rw [show (z + j) - (X + j') = (z - X) + (j - j') by ring]
    exact (abs_add_le _ _).trans (add_le_add ez j2)
  set D2 := e₅₃ * |X| + 1 / 2 ^ 200 + 1001 / 1000 * D1 with hD2
  have hD20 : 0 ≤ D2 := by positivity
  obtain ⟨l', l1, l2⟩ := clamp (a := l) (t := X + j') (D := e₅₃ * |X + j'| + 1 / 2 ^ 200)
    (η := 1001 / 1000 * D2) (by positivity) (by positivity) (by
      have t1 := abs_add_le (l - (z + j)) ((z + j) - (X + j'))
      rw [sub_add_sub_cancel] at t1
      have t2 := abs_le_of_sub d2
      norm_num [-abs_mul] at el ⊢; linarith only [t1, t2, el, d2, hD20])
  refine ⟨g', j', l', g1, j1, l1, l2.trans ?_⟩
  rw [hD2, hD1]; norm_num; linarith only [hX0, hXg]

/-! ## The kernel -/

/-- **The kernel** on the first stage's range: `Ts + l ≈ tanh x`. -/
theorem tqVN {T : List (BitVec 64)} (hT : tqTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqLN T x) ∧
      1 / 20 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqLN T x)| ≤ 35 / 1000 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLN T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * (27 / 10) * |val (tqLN T x)| + 1 / 2 ^ 100 ∧
      |val (tqLN T x)| ≤ |val (a64Sgn (tqTabF T x 0#64) x)| / 49 := by
  obtain ⟨i, σ, hi, hidx, hσb, fr, hr, hrc, hxe⟩ := tqRed hx h1 h2
  obtain ⟨hlen, htab⟩ := tqTab_spec hT
  obtain ⟨fT, fTl, fA, fAl, t0, t1, tl, a0, a1, al, tT, tA⟩ := htab i hi
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold tqLN
  dsimp only
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    tqTabF_eq hlen (hi.trans (by norm_num)) hidx 0 (by norm_num), tqTabF_eq hlen (hi.trans (by norm_num)) hidx 1 (by norm_num),
    tqTabF_eq hlen (hi.trans (by norm_num)) hidx 2 (by norm_num), tqTabF_eq hlen (hi.trans (by norm_num)) hidx 3 (by norm_num)]
  set T0 := tqE T i 0
  set Tl := tqE T i 1
  set A := tqE T i 2
  set Al := tqE T i 3
  set r := x - tqMid x
  set c : ℝ := (tqM i : ℝ) / 1024 with hcd
  set R : ℝ := σ * val r with hRd
  have hR : |R| ≤ 1 / 32 := by rw [hRd, abs_mul, hσa, one_mul]; exact hr
  have t1' : val T0 ≤ 1 := t1.trans (by norm_num)
  have t0' : 0 ≤ val T0 := by linarith only [t0]
  have bT : |val T0| ≤ 1 := by rw [abs_of_nonneg t0']; exact t1'
  have bA : |val A| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bAl : |val Al| ≤ 1 / 2 ^ 53 := al.trans (div_le_div_of_nonneg_right a1 (by positivity))
  obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
  obtain ⟨fTls, vTls⟩ := sgn_spec fTl hσb
  obtain ⟨frs, vrs⟩ := sgn_spec fr hσb
  rw [← hRd] at vrs
  have bTls : |val (a64Sgn Tl x)| ≤ 1 / 2 ^ 54 := by rw [vTls, abs_mul, hσa, one_mul]; exact tl
  -- `w` and `v`
  obtain ⟨fw, -, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_m 10 (by norm_num) ((pm hr hr).trans (by norm_num)) (B := e₅₃ / 1000) (by norm_num)
  rw [← mul_val fw, show val r * val r = R ^ 2 by
    rw [hRd, show (σ * val r) ^ 2 = σ * σ * (val r * val r) by ring, hσ2, one_mul]] at ew
  have hrs : |val (a64Sgn r x)| ≤ 1 / 32 := by rw [vrs]; exact hR
  obtain ⟨fv, -, -⟩ := rn_mul fT frs bT hrs (by norm_num)
  have ev := rnd_m 5 (by norm_num) ((pm bT hrs).trans (by norm_num)) (B := e₅₃ / 31) (by norm_num)
  rw [← mul_val fv, vrs] at ev
  obtain ⟨fg, eg, bg0⟩ := tqGN_spec t0' t1' hR fw fv ew ev
  set g := tqGN (r * r) (T0 * a64Sgn r x)
  -- `z`, `i`, `j` and `l`
  obtain ⟨fz, -, bz⟩ := rn_mul fA fr bA hr (by norm_num)
  have ez := weaken_η (roundAt_err (val A * val r))
  rw [← mul_val fz] at ez
  have bg : |val g| ≤ 1 := bg0.trans (by norm_num)
  obtain ⟨f1, -, -⟩ := rn_mul fr fAl hr bAl (by norm_num)
  have e1 := rnd_m 58 (by norm_num) ((pm hr bAl).trans (by norm_num)) (B := 1 / 2 ^ 108) (by norm_num)
  rw [← mul_val f1] at e1
  have b1 : |val (r * Al)| ≤ 1 / 2 ^ 54 := by
    have := abs_le_of_sub e1; have h2 := pm hr bAl; norm_num at this h2 ⊢; linarith only [this, h2]
  obtain ⟨fi, -, bi⟩ := rn_add f1 fTls b1 bTls (by norm_num)
  have e2 := rnd_m 53 (by norm_num) ((abs_add_le _ _).trans ((add_le_add b1 bTls).trans
    (by norm_num))) (B := 1 / 2 ^ 107 + 1 / 2 ^ 200) (by norm_num)
  rw [← add_val fi] at e2
  have ei : |val (r * Al + a64Sgn Tl x) - (val r * val Al + val (a64Sgn Tl x))| ≤ 1 / 2 ^ 106 := by
    rw [show val (r * Al + a64Sgn Tl x) - (val r * val Al + val (a64Sgn Tl x)) =
      (val (r * Al + a64Sgn Tl x) - (val (r * Al) + val (a64Sgn Tl x))) + (val (r * Al) - val r * val Al) by ring]
    exact (abs_add_le _ _).trans ((add_le_add e2 e1).trans (by norm_num))
  set ii := r * Al + a64Sgn Tl x
  obtain ⟨fp, -, bp⟩ := rn_mul fz fg bz bg (by norm_num)
  have ep := weaken_η (roundAt_err (val (A * r) * val g))
  rw [← mul_val fp] at ep
  obtain ⟨fj, -, bj⟩ := rn_add fp fi bp bi (by norm_num)
  have ej := weaken_η (roundAt_err (val (A * r * g) + val ii))
  rw [← add_val fj] at ej
  set j := A * r * g + ii
  obtain ⟨fl, -, -⟩ := rn_add fz fj bz bj (by norm_num)
  have el := weaken_η (roundAt_err (val (A * r) + val j))
  rw [← add_val fl] at el
  set l := A * r + j
  -- on the side of `|x|`
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  have ezs : |σ * val (A * r) - val A * R| ≤ e₅₃ * |val A * R| + 1 / 2 ^ 200 := by
    rw [show σ * val (A * r) - val A * R = σ * (val (A * r) - val A * val r) by rw [hRd]; ring,
      show val A * R = σ * (val A * val r) by rw [hRd]; ring, s1, s1]; exact ez
  obtain ⟨g', j', l', g1, j1, l1, dl⟩ := tq_shift (X := val A * R) (z := σ * val (A * r)) (g := val g)
    (G := tqG (val T0) R) (p := σ * val (A * r * g)) (i := σ * val ii) (j := σ * val j) (l := σ * val l)
    (a := e₅₃ * (212 / 1000)) (by norm_num) (bg0.trans (by norm_num)) ezs (eg.trans (by norm_num))
    (by rw [show σ * val (A * r * g) - σ * val (A * r) * val g = σ * (val (A * r * g) - val (A * r) * val g) by
          ring, show σ * val (A * r) * val g = σ * (val (A * r) * val g) by ring, s1, s1]; exact ep)
    (by rw [← mul_add, ← mul_sub, s1, s1]; exact ej) (by rw [← mul_add, ← mul_sub, s1, s1]; exact el)
  obtain ⟨H1', H2'⟩ := tq_err (z := σ * val (A * r)) (i := σ * val ii) (j := j') (l := l') t0 t1' hR tl a0 a1 al tT tA g1 ezs
    (by rw [sgn_abs hσ, show σ * (R * val Al + val Tl) = σ * σ * (val r * val Al) + σ * val Tl by
          rw [hRd]; ring, hσ2, one_mul, ← vTls]; exact ei) j1 l1
  have hX0 := abs_nonneg (val A * R)
  have hXg : |val A * R| * |val g| ≤ |val A * R| * (33 / 1000) := mul_le_mul_of_nonneg_left bg0 hX0
  -- `A·R` is most of `l'`
  have hX : |val A * R| ≤ 104 / 100 * |l'| + 1 / 2 ^ 50 := by
    have hg' : |g'| ≤ 33 / 1000 := by
      have := abs_le_of_sub g1; have h2 := tq_G_le t0' t1' hR; norm_num at this h2 ⊢
      linarith only [this, h2]
    have z1 := abs_le_of_sub ezs
    have z2 := pm (le_refl |σ * val (A * r)|) hg'
    have i1 : |σ * val ii| ≤ 1 / 2 ^ 52 := by
      rw [s1]; have := abs_le_of_sub e2; have h2 := abs_add_le (val (r * Al)) (val (a64Sgn Tl x))
      norm_num at this b1 bTls ⊢; linarith only [this, h2, b1, bTls]
    have j2 := abs_le_of_sub j1
    have j3 := abs_add_le (σ * val (A * r) * g') (σ * val ii)
    have l2 := abs_le_of_sub ((abs_sub_comm _ _).trans_le l1)
    have l3 := abs_sub_abs_le_abs_sub (val A * R) (-j')
    rw [sub_neg_eq_add, abs_neg] at l3
    have l4 := abs_add_le (val A * R) j'
    norm_num [-abs_mul] at z1 z2 i1 j2 l2 ⊢
    linarith only [z1, z2, i1, j2, j3, l2, l3, l4, hX0, abs_nonneg l', abs_nonneg j']
  have dl' : |σ * val l - l'| ≤ e₅₃ * (114 / 100) * |val A * R| + 1 / 2 ^ 190 := dl.trans (by
    norm_num [-abs_mul]; linarith only [hXg, hX0])
  obtain ⟨H1, H2⟩ : |val T0 + σ * val l - Real.tanh (c + R)| ≤ e₅₃ * (27 / 10) * |val l| + 1 / 2 ^ 100 ∧
      |val l| ≤ 35 / 1000 := by
    have d1 := abs_le_of_sub dl'
    have d2 := abs_le_of_sub ((abs_sub_comm _ _).trans_le dl')
    rw [s1] at d1 d2
    have d3 := abs_add_le (val T0 + l' - Real.tanh (c + R)) (σ * val l - l')
    rw [show val T0 + l' - Real.tanh (c + R) + (σ * val l - l') = val T0 + σ * val l - Real.tanh (c + R) by
      ring] at d3
    norm_num [-abs_mul] at H1' H2' dl' d1 d2 hX ⊢
    constructor
    · linarith only [H1', H2', dl', d2, d3, hX, abs_nonneg (val l), abs_nonneg l']
    · linarith only [H2', d1, hX]
  have hY : Real.tanh (val x) = σ * Real.tanh (c + R) := by
    have : val x = σ * (c + R) := by
      rw [hxe, hRd, mul_add, ← mul_assoc, hσ2, one_mul]
    rw [this]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  refine ⟨fTs, fl, ?_, ?_, H2, ?_, ?_⟩
  · rw [vTs, s1, abs_of_nonneg t0']; exact t0
  · rw [vTs, s1]; exact bT
  · rw [vTs, hY, show σ * val T0 + val l - σ * Real.tanh (c + R) =
      σ * (val T0 + σ * val l - Real.tanh (c + R)) - (σ * σ - 1) * val l by ring, hσ2, sub_self,
      zero_mul, sub_zero, s1]
    exact H1
  · have hc0 : 0 < c := by
      have : 0 < tqM i := by unfold tqM; positivity
      rw [hcd]; positivity
    have h3 := tanh_row (R := R) hc0 (by
      rw [hRd, s1, hcd]; have := tqM_ge i; linarith only [this, hrc]) hR
    have h4 := abs_sub_abs_le_abs_sub (σ * val l) (Real.tanh (c + R) - Real.tanh c)
    rw [show σ * val l - (Real.tanh (c + R) - Real.tanh c) = (val T0 + σ * val l - Real.tanh (c + R)) -
      ((val T0 + val Tl - Real.tanh c) - val Tl) by ring, s1] at h4
    have h5 := abs_sub (val T0 + σ * val l - Real.tanh (c + R)) ((val T0 + val Tl - Real.tanh c) - val Tl)
    have h6 := abs_sub (val T0 + val Tl - Real.tanh c) (val Tl)
    have h7 := (abs_le.1 tT).1
    have h8 := (abs_le.1 tl).2
    rw [vTs, s1, abs_of_nonneg t0']
    norm_num at H1 H2 tT tl h7 h8 ⊢
    linarith only [H1, H2, tT, tl, h3, h4, h5, h6, h7, h8, t0]

/-- **The kernel** from 4 to 20: `Ts + l ≈ tanh x`. -/
theorem tqVBN {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 4 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqLN T x) ∧
      99 / 100 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqLN T x)| ≤ 13 / 10 ^ 5 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLN T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * (27 / 10) * |val (tqLN T x)| + 11 / 2 ^ 64 := by
  obtain ⟨i, σ, hi, hi4, hidx, hσb, fr, hrc, hxe⟩ := tqRedW hx (le_trans (by norm_num) h1) h2
  have hi1 : 192 ≤ i := by
    by_contra hc
    exact absurd (hi4.2 (not_le.1 hc)) (not_lt.2 h1)
  have hlen := (tqTab_spec hT).1
  obtain ⟨fT, fTl, fA, fAl, t0, t1, tl, a0, a7, al, tT, tA⟩ := tqTabB_spec hlen hTB hi1 hi
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold tqLN
  dsimp only
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    tqTabF_eq hlen hi hidx 0 (by norm_num), tqTabF_eq hlen hi hidx 1 (by norm_num),
    tqTabF_eq hlen hi hidx 2 (by norm_num), tqTabF_eq hlen hi hidx 3 (by norm_num)]
  set T0 := tqE T i 0
  set Tl := tqE T i 1
  set A := tqE T i 2
  set Al := tqE T i 3
  set r := x - tqMid x
  set c : ℝ := (tqM i : ℝ) / 1024 with hcd
  set R : ℝ := σ * val r with hRd
  have hRr : |R| = |val r| := by rw [hRd, abs_mul, hσa, one_mul]
  obtain ⟨hR, a1', hAR, hcv⟩ := slope_conv hi1 hi a0 a7 (R := R) (by rw [hRr]; exact hrc)
  have hr : |val r| ≤ 1 / 4 := by rw [← hRr]; exact hR
  have a1 : val A ≤ 1 := a1'.trans (by norm_num)
  have t1' : val T0 ≤ 1 := t1
  have t0' : 0 ≤ val T0 := by linarith only [t0]
  have bT : |val T0| ≤ 1 := by rw [abs_of_nonneg t0']; exact t1'
  have bA : |val A| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bAl : |val Al| ≤ 1 / 2 ^ 53 := al.trans (div_le_div_of_nonneg_right a1 (by positivity))
  obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
  obtain ⟨fTls, vTls⟩ := sgn_spec fTl hσb
  obtain ⟨frs, vrs⟩ := sgn_spec fr hσb
  rw [← hRd] at vrs
  have bTls : |val (a64Sgn Tl x)| ≤ 1 / 2 ^ 54 := by rw [vTls, abs_mul, hσa, one_mul]; exact tl
  -- `w` and `v`
  obtain ⟨fw, -, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_m 4 (by norm_num) ((pm hr hr).trans (by norm_num)) (B := e₅₃ / 31) (by norm_num)
  rw [← mul_val fw, show val r * val r = R ^ 2 by
    rw [hRd, show (σ * val r) ^ 2 = σ * σ * (val r * val r) by ring, hσ2, one_mul]] at ew
  have hrs : |val (a64Sgn r x)| ≤ 1 / 4 := by rw [vrs]; exact hR
  obtain ⟨fv, -, -⟩ := rn_mul fT frs bT hrs (by norm_num)
  have ev := rnd_m 2 (by norm_num) ((pm bT hrs).trans (by norm_num)) (B := e₅₃ / 7) (by norm_num)
  rw [← mul_val fv, vrs] at ev
  obtain ⟨fg, eg, bg0⟩ := tqGN_specB t0' t1' hR fw fv ew ev
  set g := tqGN (r * r) (T0 * a64Sgn r x)
  -- `z`, `i`, `j` and `l`
  obtain ⟨fz, -, bz⟩ := rn_mul fA fr bA hr (by norm_num)
  have ez := weaken_η (roundAt_err (val A * val r))
  rw [← mul_val fz] at ez
  have bg : |val g| ≤ 1 := bg0.trans (by norm_num)
  obtain ⟨f1, -, -⟩ := rn_mul fr fAl hr bAl (by norm_num)
  have e1 := rnd_m 55 (by norm_num) ((pm hr bAl).trans (by norm_num)) (B := 1 / 2 ^ 108) (by norm_num)
  rw [← mul_val f1] at e1
  have b1 : |val (r * Al)| ≤ 1 / 2 ^ 54 := by
    have := abs_le_of_sub e1; have h2 := pm hr bAl; norm_num at this h2 ⊢; linarith only [this, h2]
  obtain ⟨fi, -, bi⟩ := rn_add f1 fTls b1 bTls (by norm_num)
  have e2 := rnd_m 53 (by norm_num) ((abs_add_le _ _).trans ((add_le_add b1 bTls).trans
    (by norm_num))) (B := 1 / 2 ^ 107 + 1 / 2 ^ 200) (by norm_num)
  rw [← add_val fi] at e2
  have ei : |val (r * Al + a64Sgn Tl x) - (val r * val Al + val (a64Sgn Tl x))| ≤ 1 / 2 ^ 106 := by
    rw [show val (r * Al + a64Sgn Tl x) - (val r * val Al + val (a64Sgn Tl x)) =
      (val (r * Al + a64Sgn Tl x) - (val (r * Al) + val (a64Sgn Tl x))) + (val (r * Al) - val r * val Al) by ring]
    exact (abs_add_le _ _).trans ((add_le_add e2 e1).trans (by norm_num))
  set ii := r * Al + a64Sgn Tl x
  obtain ⟨fp, -, bp⟩ := rn_mul fz fg bz bg (by norm_num)
  have ep := weaken_η (roundAt_err (val (A * r) * val g))
  rw [← mul_val fp] at ep
  obtain ⟨fj, -, bj⟩ := rn_add fp fi bp bi (by norm_num)
  have ej := weaken_η (roundAt_err (val (A * r * g) + val ii))
  rw [← add_val fj] at ej
  set j := A * r * g + ii
  obtain ⟨fl, -, -⟩ := rn_add fz fj bz bj (by norm_num)
  have el := weaken_η (roundAt_err (val (A * r) + val j))
  rw [← add_val fl] at el
  set l := A * r + j
  -- on the side of `|x|`
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  have ezs : |σ * val (A * r) - val A * R| ≤ e₅₃ * |val A * R| + 1 / 2 ^ 200 := by
    rw [show σ * val (A * r) - val A * R = σ * (val (A * r) - val A * val r) by rw [hRd]; ring,
      show val A * R = σ * (val A * val r) by rw [hRd]; ring, s1, s1]; exact ez
  obtain ⟨g', j', l', g1, j1, l1, dl⟩ := tq_shift (X := val A * R) (z := σ * val (A * r)) (g := val g)
    (G := tqG (val T0) R) (p := σ * val (A * r * g)) (i := σ * val ii) (j := σ * val j) (l := σ * val l)
    (a := e₅₃ * (4)) (by norm_num) (bg0.trans (by norm_num)) ezs (eg.trans (by norm_num))
    (by rw [show σ * val (A * r * g) - σ * val (A * r) * val g = σ * (val (A * r * g) - val (A * r) * val g) by
          ring, show σ * val (A * r) * val g = σ * (val (A * r) * val g) by ring, s1, s1]; exact ep)
    (by rw [← mul_add, ← mul_sub, s1, s1]; exact ej) (by rw [← mul_add, ← mul_sub, s1, s1]; exact el)
  obtain ⟨H1', H2'⟩ := tq_errB (z := σ * val (A * r)) (i := σ * val ii) (j := j') (l := l') t0 t1' hR tl a0 a1' al hAR tT tA hcv g1 ezs
    (by rw [sgn_abs hσ, show σ * (R * val Al + val Tl) = σ * σ * (val r * val Al) + σ * val Tl by
          rw [hRd]; ring, hσ2, one_mul, ← vTls]; exact ei) j1 l1
  have hXa : |val A * R| ≤ 79 / 10 ^ 6 := by rw [abs_mul, abs_of_pos a0]; exact hAR
  have hXg : |val A * R| * |val g| ≤ 79 / 10 ^ 6 * (38 / 100) :=
    mul_le_mul hXa bg0 (abs_nonneg _) (by norm_num)
  have dl' : |σ * val l - l'| ≤ 1 / 4 / 2 ^ 64 := dl.trans (by
    norm_num [-abs_mul] at hXa hXg ⊢; linarith only [hXa, hXg])
  obtain ⟨H1, H2⟩ : |val T0 + σ * val l - Real.tanh (c + R)| ≤ e₅₃ * (27 / 10) * |val l| + 11 / 2 ^ 64 ∧
      |val l| ≤ 13 / 10 ^ 5 := by
    have d1 := abs_le_of_sub dl'
    have d2 := abs_le_of_sub ((abs_sub_comm _ _).trans_le dl')
    rw [s1] at d1 d2
    have d3 := abs_add_le (val T0 + l' - Real.tanh (c + R)) (σ * val l - l')
    rw [show val T0 + l' - Real.tanh (c + R) + (σ * val l - l') = val T0 + σ * val l - Real.tanh (c + R) by
      ring] at d3
    norm_num at H1' H2' dl' d1 d2 ⊢
    constructor
    · linarith only [H1', dl', d2, d3, abs_nonneg (val l)]
    · linarith only [H2', d1]
  have hY : Real.tanh (val x) = σ * Real.tanh (c + R) := by
    have : val x = σ * (c + R) := by
      rw [hxe, hRd, mul_add, ← mul_assoc, hσ2, one_mul]
    rw [this]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  refine ⟨fTs, fl, ?_, ?_, H2, ?_⟩
  · rw [vTs, s1, abs_of_nonneg t0']; exact t0
  · rw [vTs, s1]; exact bT
  · rw [vTs, hY, show σ * val T0 + val l - σ * Real.tanh (c + R) =
      σ * (val T0 + σ * val l - Real.tanh (c + R)) - (σ * σ - 1) * val l by ring, hσ2, sub_self,
      zero_mul, sub_zero, s1]
    exact H1

end Mathri.Sinh
