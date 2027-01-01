/-
`log1pf_pN` with its degree-6 polynomial by Horner's scheme in `g = f²`, for scalar code:

    P(f) = g·(g·(g·c6 + (f·c5 + c4)) + (f·c3 + c2)) + (f·c1 + c0)

one operation more than Horner's scheme in `f` (`Mathri.Log1p.F32.PnFn`) and 4 dependent steps instead of 6.
(Estrin's scheme, with `g²`, saves one step more, for another operation; on x86 it was slower in throughput.)
With FMA or without (`nf`), its error is at most that of the other (`horn2_spec`, with `|c_i| ≤ 3/4` for
`i ≥ 1`), so the instances of `Mathri.Log1p.L1P32Inst` hold it as they are.

The squares of small `f` are subnormal, which costs an assist on x86: with FMA the square is `f·f + 2^-100`
(`sq32`), and without it the fast path starts at `2^-24`. SPMD code keeps Horner's scheme in `f`: lanes off
the fast path go through the polynomial too.
-/
module

public import Mathri.Log1p.F32.PnFn
public import Mathri.Log1p.F32.PnSpec
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `a·b + c`, with FMA or without. -/
def ma32 (nf : Bool) (a b c : Binary32) : Binary32 := if nf then a * b + c else ExecFloat.Binary.fma a b c

/-- `2^-100`. -/
def wSqTiny : Nat := 0x0d800000

/-- `f²`, with `2^-100` more in the FMA: the square of a tiny `f` is then no subnormal number, which costs an
assist on x86. -/
def sq32 (nf : Bool) (f : Binary32) : Binary32 :=
  if nf then f * f else ExecFloat.Binary.fma f f (d32 wSqTiny)

/-- Horner's scheme in `f²` for 7 coefficients, in `f` for any other number. -/
def horn2 (nf : Bool) (f : Binary32) : List Nat → Binary32
  | [c0, c1, c2, c3, c4, c5, c6] =>
    let g := sq32 nf f
    ma32 nf g (ma32 nf g (ma32 nf g (d32 c6) (ma32 nf f (d32 c5) (d32 c4))) (ma32 nf f (d32 c3) (d32 c2)))
      (ma32 nf f (d32 c1) (d32 c0))
  | cs => if nf then lpn32Horn f cs else lp32Horn f cs

/-- The fast path. -/
def l1p32H2Fast (nf : Bool) (P : LP32Words) (x : Binary32) : Binary32 :=
  if nf then l1pn32FastH (fun f => horn2 true f P.cs) P x else l1p32FastH (fun f => horn2 false f P.cs) P x

/-! ## The program -/

def ma32IR (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f32) : Exp Γ .f32 :=
  if nf then .add (.mul a b) c else .fma a b c

/-- `horn2` at the variable 0. -/
def horn2IR (nf : Bool) {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32
  | [c0, c1, c2, c3, c4, c5, c6] =>
    -- g: [f, …];  [g, f, …]
    .let_ "g" (if nf then .mul (v# 0) (v# 0) else .fma (v# 0) (v# 0) (.f32 wSqTiny))
      (ma32IR nf (v# 0)
        (ma32IR nf (v# 0) (ma32IR nf (v# 0) (.f32 c6) (ma32IR nf (v# 1) (.f32 c5) (.f32 c4)))
          (ma32IR nf (v# 1) (.f32 c3) (.f32 c2)))
        (ma32IR nf (v# 1) (.f32 c1) (.f32 c0)))
  | cs => if nf then lpn32HornIR cs else lp32HornIR cs

/-- The fast path, on `x` on top of the context. -/
def l1p32H2FastIR (nf : Bool) (P : LP32Words) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  l1p32RedIR P
    -- f: [kc, t, s, kk, u, x];  [f, kc, …]
    (.note (.rem "f ~ (1 + x)*2^-k - 1; the result is f*P(f) + kc, P by Horner's scheme in g = f^2.") <|
     .let_ "f" (ma32IR nf (v# 5) (v# 2) (v# 1)) (ma32IR nf (v# 0) (horn2IR nf P.cs) (v# 1)))

private theorem hornIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lp32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lp32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornIR_eval f ρ (c' :: cs)
    simp only [lp32HornIR, lp32Horn, Exp.evalP, Env.get, ih]

private theorem hornnIR_eval {Γ : List Ty} (f : Binary32) (ρ : Env Γ) :
    ∀ cs : List Nat, (lpn32HornIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) =
      lpn32Horn f cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have ih := hornnIR_eval f ρ (c' :: cs)
    simp only [lpn32HornIR, lpn32Horn, Exp.evalP, Env.get, ih]

private theorem horn2IR_eval (nf : Bool) {Γ : List Ty} (f : Binary32) (ρ : Env Γ) (cs : List Nat) :
    (horn2IR nf cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f ρ) = horn2 nf f cs := by
  unfold horn2IR horn2
  split
  · cases nf <;> rfl
  · cases nf
    · exact hornIR_eval f ρ _
    · exact hornnIR_eval f ρ _

theorem l1p32H2FastIR_eval (nf : Bool) (P : LP32Words) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (l1p32H2FastIR nf P).eval (.cons x ρ) = l1p32H2Fast nf P x := by
  unfold Exp.eval l1p32H2FastIR l1p32RedIR l1p32H2Fast
  cases nf <;> simp only [ma32IR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, horn2IR_eval] <;> rfl

/-- `mathri_log1pf_pN_h2`, around the program `slow` of the other inputs. -/
def l1p32H2Fn (nf : Bool) (P : LP32Words) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .note (.rem (if nf then "Fast path for 2^-24 <= |x| < 2^23 and x > -1, else log1pf_p0."
      else "Fast path for 0 < |x| < 2^126 and x > -1, else log1pf_p0.")) <|
    .ite (l1p32TIR !nf) (l1p32H2FastIR nf P) slow⟩

theorem l1p32H2Fn_run (nf : Bool) (P : LP32Words) {slow : Exp [.f32] .f32} {slowF : Binary32 → Binary32}
    (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String) (x : Binary32) :
    (l1p32H2Fn nf P slow name).run x = l1p32F (!nf) (l1p32H2Fast nf P) slowF x := by
  have h0 := hs x
  have h1 := l1p32H2FastIR_eval nf P x (.nil)
  unfold Exp.eval at h0 h1
  unfold l1p32H2Fn Fn1.run Exp.eval l1p32F
  simp only [Exp.evalP, l1p32TIR_eval, decide_eq_true_eq, h0, h1]

/-! ## The error -/

private theorem ma32_ok (nf : Bool) {a b c : Binary32} {Z A B E : ℝ} (fa : Fin32 a) (fb : Fin32 b)
    (fc : Fin32 c) (hA : |val a * val b| ≤ A) (hB : |val a * val b + val c| ≤ B) (hA1 : A ≤ 10)
    (hB1 : B ≤ 10) (hE : |val a * val b + val c - Z| ≤ E) :
    Fin32 (ma32 nf a b c) ∧ |val (ma32 nf a b c) - Z| ≤ E + (B + A) / 2 ^ 24 + 1 / 2 ^ 40 := by
  have hu : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
  have hη : (η : ℝ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b127 : (30 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have A0 := (abs_nonneg _).trans hA
  have key : ∀ {r : Binary32}, |val r - (val a * val b + val c)| ≤ (B + A) / 2 ^ 24 + 1 / 2 ^ 40 →
      |val r - Z| ≤ E + (B + A) / 2 ^ 24 + 1 / 2 ^ 40 := fun h => by
    have := abs_sub_le (val ‹Binary32›) (val a * val b + val c) Z
    linarith only [this, h, hE]
  cases nf
  · have f : Fin32 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (hB.trans (by linarith only [hB1, b127]))
    refine ⟨f, key ?_⟩
    show |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    have := fma_err f
    rw [hu] at this
    linarith only [this, hB, hη, A0]
  · have f1 : Fin32 (a * b) := mul_fin fa fb (hA.trans (by linarith only [hA1, b127]))
    have e1 := mul_err f1
    rw [hu] at e1
    have t := abs_add_le (val (a * b) - val a * val b) (val a * val b + val c)
    rw [show val (a * b) - val a * val b + (val a * val b + val c) = val (a * b) + val c by ring] at t
    have f2 : Fin32 (a * b + c) := add_fin f1 fc (by linarith only [t, e1, hA, hB, hA1, hB1, hη, b127])
    have e2 : |val (a * b + c) - (val (a * b) + val c)| ≤ u * |val (a * b) + val c| + η :=
      (ExecFloat.Binary.abs_toReal_add_sub_le f2).trans (halfUlp_le _)
    rw [hu] at e2
    refine ⟨f2, key ?_⟩
    show |val (a * b + c) - _| ≤ _
    have t2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
      val (a * b + c) - (val a * val b + val c) by ring] at t2
    linarith only [t, t2, e1, e2, hA, hB, hA1, hB1, hη]

/-- The coefficients but the first are at most `3/4`. -/
def horn2OK : List ℚ → Bool
  | [_, q1, q2, q3, q4, q5, q6] => decide (|q1| ≤ 3 / 4) && decide (|q2| ≤ 3 / 4) && decide (|q3| ≤ 3 / 4) &&
    decide (|q4| ≤ 3 / 4) && decide (|q5| ≤ 3 / 4) && decide (|q6| ≤ 3 / 4)
  | _ => false

/-- `|a·b| ≤ A·B`. -/
private theorem pmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem sq32_ok (nf : Bool) {f : Binary32} (ff : Fin32 f) (hf : |val f| ≤ 41 / 100) :
    Fin32 (sq32 nf f) ∧ |val (sq32 nf f) - val f * val f| ≤ 1 / 2 ^ 24 * |val f * val f| + 1 / 2 ^ 60 := by
  have hu : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
  have hη : (η : ℝ) ≤ 1 / 2 ^ 70 := by
    rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have b127 : (30 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have g0 : |val f * val f| ≤ 1681 / 10000 := by
    rw [abs_mul]; exact (mul_le_mul hf hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  cases nf
  · obtain ⟨ft, vt⟩ := F32.of_decodes (w := wSqTiny) (q := 1 / 2 ^ 100) (by decide +kernel)
    have vt' : val (d32 wSqTiny) = 1 / 2 ^ 100 := by unfold d32; rw [vt]; norm_num
    have s0 := abs_add_le (val f * val f) (val (d32 wSqTiny))
    have a0 : |val (d32 wSqTiny)| ≤ 1 / 2 ^ 100 := by rw [vt', abs_of_pos (by norm_num)]
    have fg := fma_fin ff ff ft (by linarith only [s0, a0, g0, b127])
    refine ⟨fg, ?_⟩
    have e := fma_err fg
    rw [hu] at e
    have t := abs_sub_le (val (ExecFloat.Binary.fma f f (d32 wSqTiny))) (val f * val f + val (d32 wSqTiny)) (val f * val f)
    rw [add_sub_cancel_left] at t
    exact t.trans (by linarith only [e, s0, a0, hη])
  · have fg : Fin32 (f * f) := mul_fin ff ff (g0.trans (by linarith only [b127]))
    refine ⟨fg, ?_⟩
    have e := mul_err fg
    rw [hu] at e
    exact e.trans (by linarith only [hη])

/-- **Horner's scheme in `f²`** in binary32, on `|f| ≤ 0.41`: within `7u` of `P(f)`, `|P(f)| ≤ 3`. -/
theorem horn2_spec (nf : Bool) {f : Binary32} (ff : Fin32 f) (hf : |val f| ≤ 41 / 100) {ws : List Nat}
    {qs : List ℚ} (hd : lp32Dec ws qs = true) (hq : horn2OK qs = true) :
    Fin32 (horn2 nf f ws) ∧
      |val (horn2 nf f ws) - hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 7 / 2 ^ 24 ∧
      |hornR (qs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3 := by
  unfold horn2OK at hq
  split at hq
  case h_2 => exact absurd hq (by decide)
  next q0 q1 q2 q3 q4 q5 q6 =>
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, ws⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp [lp32Dec] at hd; done)
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq, and_true] at hd hq
    obtain ⟨⟨d0, b0⟩, ⟨d1, -⟩, ⟨d2, -⟩, ⟨d3, -⟩, ⟨d4, -⟩, ⟨d5, -⟩, ⟨d6, -⟩⟩ := hd
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hq
    have cast : ∀ {q : ℚ} {r : ℚ}, |q| ≤ r → |(q : ℝ)| ≤ r := fun h => by
      have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
    replace b0 := cast b0; replace b1 := cast b1; replace b2 := cast b2; replace b3 := cast b3
    replace b4 := cast b4; replace b5 := cast b5; replace b6 := cast b6
    push_cast at b0 b1 b2 b3 b4 b5 b6
    obtain ⟨f0, v0⟩ : Fin32 (d32 w0) ∧ val (d32 w0) = (q0 : ℝ) := of_decodes d0
    obtain ⟨f1, v1⟩ : Fin32 (d32 w1) ∧ val (d32 w1) = (q1 : ℝ) := of_decodes d1
    obtain ⟨f2, v2⟩ : Fin32 (d32 w2) ∧ val (d32 w2) = (q2 : ℝ) := of_decodes d2
    obtain ⟨f3, v3⟩ : Fin32 (d32 w3) ∧ val (d32 w3) = (q3 : ℝ) := of_decodes d3
    obtain ⟨f4, v4⟩ : Fin32 (d32 w4) ∧ val (d32 w4) = (q4 : ℝ) := of_decodes d4
    obtain ⟨f5, v5⟩ : Fin32 (d32 w5) ∧ val (d32 w5) = (q5 : ℝ) := of_decodes d5
    obtain ⟨f6, v6⟩ : Fin32 (d32 w6) ∧ val (d32 w6) = (q6 : ℝ) := of_decodes d6
    have hu : (u : ℝ) = 1 / 2 ^ 24 := by norm_num [u]
    have hη : (η : ℝ) ≤ 1 / 2 ^ 60 := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have b127 : (30 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    set t := val f with ht
    -- the linear parts
    have lin : ∀ {a b : Binary32} {p q : ℝ} {B : ℝ}, Fin32 a → Fin32 b → val a = p → val b = q →
        |p| ≤ 3 / 4 → |q| ≤ B → B ≤ 3 / 2 → Fin32 (ma32 nf f a b) ∧
          |val (ma32 nf f a b) - (t * p + q)| ≤ (B + 616 / 1000) / 2 ^ 24 ∧ |t * p + q| ≤ B + 308 / 1000 := by
      intro a b p q B fa fb ha hb hp hq hB
      have k := pmul hf hp
      have k2 := abs_add_le (t * p) q
      obtain ⟨g, e⟩ := ma32_ok nf (Z := t * p + q) (A := 3075 / 10000) (B := B + 3075 / 10000) (E := 0) ff fa fb
        (by rw [ha]; linarith only [k]) (by rw [ha, hb]; linarith only [k, k2, hq]) (by norm_num)
        (by linarith only [hB]) (by rw [ha, hb, sub_self, abs_zero])
      exact ⟨g, by linarith only [e], by linarith only [k, k2, hq]⟩
    obtain ⟨gA, eA, bA⟩ := lin f1 f0 v1 v0 b1 b0 (by norm_num)
    obtain ⟨gB, eB, bB⟩ := lin f3 f2 v3 v2 b3 b2 (by norm_num)
    obtain ⟨gC, eC, bC⟩ := lin f5 f4 v5 v4 b5 b4 (by norm_num)
    -- the square
    have g0 : |t * t| ≤ 1681 / 10000 := (pmul hf hf).trans (by norm_num)
    obtain ⟨fg, eg⟩ := sq32_ok nf ff hf
    rw [← ht] at eg
    have g1 : |val (sq32 nf f)| ≤ 1682 / 10000 := by
      have := abs_sub_abs_le_abs_sub (val (sq32 nf f)) (t * t); linarith only [this, eg, g0, hη]
    have eg' : |val (sq32 nf f) - t * t| ≤ 1682 / 10000 / 2 ^ 24 := by linarith only [eg, g0, hη]
    -- a product of approximations and a sum
    have two : ∀ {a b c : Binary32} {X Y V ea eb ec A B C : ℝ}, Fin32 a → Fin32 b → Fin32 c →
        |val a| ≤ A → |val a - X| ≤ ea / 2 ^ 24 → |val b - Y| ≤ eb / 2 ^ 24 → |val c - V| ≤ ec / 2 ^ 24 →
        |X| ≤ A → |Y| ≤ B → |V| ≤ C → A ≤ 1 → B ≤ 2 → C ≤ 2 → ea ≤ 10 → eb ≤ 10 → ec ≤ 10 → 0 ≤ eb →
        Fin32 (ma32 nf a b c) ∧ |val (ma32 nf a b c) - (X * Y + V)| ≤
          (ea * B + A * eb + ec + (2 * (A * B) + C) + 1 / 1000) / 2 ^ 24 ∧ |X * Y + V| ≤ A * B + C := by
      intro a b c X Y V ea eb ec A B C fa fb fc ha hX hY hV aX aY aV hA hB hC h1 h2 h3 h4
      have A0 := (abs_nonneg _).trans ha
      have B0 := (abs_nonneg _).trans aY
      have bb : |val b| ≤ B + 1 / 2 ^ 20 := by
        have := abs_sub_abs_le_abs_sub (val b) Y; linarith only [this, hY, aY, h2]
      have bc : |val c| ≤ C + 1 / 2 ^ 20 := by
        have := abs_sub_abs_le_abs_sub (val c) V; linarith only [this, hV, aV, h3]
      have p := pmul ha bb
      have t1 := abs_add_le (val a * val b) (val c)
      have p' : A * (B + 1 / 2 ^ 20) ≤ A * B + 1 / 2 ^ 20 := by
        have := mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 20); linarith only [this]
      have AB : A * B ≤ 2 := (mul_le_mul hA hB B0 (by norm_num)).trans (by norm_num)
      have e : val a * val b + val c - (X * Y + V) = (val a - X) * Y + val a * (val b - Y) + (val c - V) := by
        ring
      have E : |val a * val b + val c - (X * Y + V)| ≤ (ea * B + A * eb + ec) / 2 ^ 24 := by
        rw [e]
        have a1 := abs_add_le ((val a - X) * Y + val a * (val b - Y)) (val c - V)
        have a2 := abs_add_le ((val a - X) * Y) (val a * (val b - Y))
        have m1 := pmul hX aY
        have m2 := pmul ha hY
        linarith only [a1, a2, m1, m2, hV]
      obtain ⟨g, r⟩ := ma32_ok nf (A := A * B + 1 / 2 ^ 20) (B := A * B + C + 1 / 2 ^ 19) fa fb fc
        (by linarith only [p, p']) (by linarith only [t1, p, p', bc]) (by linarith only [AB])
        (by linarith only [AB, hC]) E
      refine ⟨g, by linarith only [r], ?_⟩
      have m := pmul aX aY
      have := abs_add_le (X * Y) V
      linarith only [this, m, aV]
    obtain ⟨gK, eK, bK⟩ := two (A := 1682 / 10000) fg f6 gC g1 eg'
      (Y := q6) (eb := 0) (by rw [v6]; norm_num) eC
      (g0.trans (by norm_num)) b6 bC (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl
    obtain ⟨gL, eL, bL⟩ := two (A := 1682 / 10000) fg gK gB g1 eg' eK eB (g0.trans (by norm_num)) bK bB
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨gP, eP, bP⟩ := two (A := 1682 / 10000) fg gL gA g1 eg' eL eA (g0.trans (by norm_num)) bL bA
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ev : hornR ([q0, q1, q2, q3, q4, q5, q6].map (fun q : ℚ => (q : ℝ))) t =
        t * t * (t * t * (t * t * q6 + (t * q5 + q4)) + (t * q3 + q2)) + (t * q1 + q0) := by
      clear eP bP eK eL bK bL eA eB eC bA bB bC eg eg' two lin
      simp only [List.map_cons, List.map_nil, hornR]; ring
    rw [ev]
    exact ⟨gP, eP.trans (by norm_num), bP.trans (by norm_num)⟩

/-- **The fast path**: within `2^N` ulp of `log_b(1 + x)`. -/
theorem l1p32H2Fast_spec (nf : Bool) {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) (hE : horn2OK cs = true) {x : Binary32} (hx : Fin32 x)
    (hd : L1PDom (!nf) (val x)) (h1 : -1 < val x) :
    Fin32 (l1p32H2Fast nf P x) ∧ |val (l1p32H2Fast nf P x) - Real.log (1 + val x) / baseL b2| ≤
      2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  cases nf
  · rw [show l1p32H2Fast false P x = l1p32FastH (fun f => horn2 false f P.cs) P x from rfl]
    refine l1p32FastH_wide hI (H := fun f => horn2 false f P.cs) (fun f ff hf => ?_) hx hd.2 h1
    obtain ⟨a, b, c⟩ := horn2_spec false ff hf hdec.2 hE
    exact ⟨a, b.trans (by norm_num), c⟩
  · rw [show l1p32H2Fast true P x = l1pn32FastH (fun f => horn2 true f P.cs) P x from rfl]
    exact l1pn32FastH_spec hI (H := fun f => horn2 true f P.cs)
      (fun f ff hf => horn2_spec true ff hf hdec.2 hE) hx hd.1 hd.2 h1

/-- **`log1pf_pN_h2`** as a program, around a faithful `f0`. -/
theorem l1p32H2Fn_log1p (nf : Bool) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst false P ch cs φ N) (hE : horn2OK cs = true) {f0 : Mathri.IR.Fn1}
    (hs : Log1pSpec32 f0.run 0) (name : String) : Log1pSpec32 (l1p32H2Fn nf P f0.body name).run N := by
  rw [show (l1p32H2Fn nf P f0.body name).run = l1p32F (!nf) (l1p32H2Fast nf P) f0.run from
    funext (l1p32H2Fn_run nf P (fun _ => rfl) name)]
  refine l1p32F_spec (fun x hx hd h1 => ?_) hs
  have := l1p32H2Fast_spec nf hI hE hx hd h1
  rwa [Log2.baseL_false, div_one] at this

end Mathri.Log1p
