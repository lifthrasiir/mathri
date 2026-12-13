/-
The binary32 `log2f_p0`: the kernel of `Mathri.Log2.F32.Fn` on the same tables, with a polynomial of
degree `3` evaluated with FMA in place of the one of degree `7`,

    q = fma(w, fma(w, Q3, Q2), Q1)                  ≈ log2(1 + w)/w on |w| ≤ 1/256
    y = (k + Lh[i]) + fma(w, q, Ll[i])

then `rnd(y)` inside the same shell (`Mathri.Log2.l2Shell`). The coefficients are checked against
the Taylor polynomial of degree `7` over `log 2` by `interval` (`L2QInst.approx`), to `3/4·2^-27`; with
the rounding of the three FMAs the tail is within `2^-27·|w|` of `log2 (1 + w)` (`l2qTail_ok`), the
kernel within `0.6·2^-26` of `log2 x` relative to it (`l2qKer_spec`), and the function faithful
(`l2qFn_faithful`).
-/
module

public import Mathri.Log2.F32.Spec
public import Mathri.Sin.F64.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The tail `fma(w, fma(w, fma(w, Q3, Q2), Q1), Ll)`, with the coefficient words `q1 q2 q3`. -/
def l2qTail (q1 q2 q3 : Nat) (w ll : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w
    (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (f64w q3) (f64w q2)) (f64w q1)) ll

/-- The tail, with `w` on top of the context. -/
def l2qTailIR (q1 q2 q3 : Nat) (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 :=
  .fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 q3) (.f64 q2)) (.f64 q1)) ll

/-- The kernel. -/
abbrev l2qKerF (W : L2Words) (q1 q2 q3 : Nat) : Binary32 → Binary64 := l2KerG W (l2qTail q1 q2 q3)

/-- The function an instance names. -/
def l2qFn (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellIR (l2KerIRG W (l2qTailIR q1 q2 q3)) []⟩

theorem l2qKerIR_eval (W : L2Words) (q1 q2 q3 : Nat) (ux : BitVec 32) (x : Binary32) :
    (l2KerIRG W (l2qTailIR q1 q2 q3)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = l2qKerF W q1 q2 q3 x :=
  l2KerIRG_eval W (tlF := l2qTail q1 q2 q3) (fun e ρ => by
    cases ρ
    simp only [l2qTailIR, Exp.evalP, Env.get]
    rfl) ux x

private theorem l2qFn_run (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (l2qFn W q1 q2 q3 name).run x = l2Shell (l2qKerF W q1 q2 q3) [] x :=
  l2ShellIR_run (l2qKerIR_eval W q1 q2 q3) [] _ x

/-! ## The coefficients -/

/-- The obligations of the coefficient words `q1 q2 q3`, with their values `c1 c2 c3`: `c1 + c2·w +
c3·w²` within `3/4·2^-27` of the Taylor polynomial of `log2 (1 + w)/w`, in Horner form so that
`interval` sees the cancellation. -/
structure L2QInst (q1 q2 q3 : Nat) (c1 c2 c3 : ℚ) : Prop where
  dec : (F64.decodes q1 c1 && F64.decodes q2 c2 && F64.decodes q3 c3) = true
  bnd : |c1| ≤ 1443 / 1000 ∧ |c2| ≤ 73 / 100 ∧ |c3| ≤ 49 / 100
  approx : ∀ w ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |((c1 : ℝ) - 1 / Real.log 2) + w * (((c2 : ℝ) + 1 / (2 * Real.log 2)) +
      w * (((c3 : ℝ) - 1 / (3 * Real.log 2)) + w * (1 / (4 * Real.log 2) +
        w * (-1 / (5 * Real.log 2) + w * (1 / (6 * Real.log 2) + w * (-1 / (7 * Real.log 2)))))))| ≤
      3 / 4 / 2 ^ 27

/-- **The approximation**: `w·(c1 + c2·w + c3·w²)` against `log2 (1 + w)`. -/
theorem l2qApprox {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {w : ℝ}
    (hw : |w| ≤ 1 / 256) :
    |w * ((c1 : ℝ) + w * ((c2 : ℝ) + w * c3)) - Real.logb 2 (1 + w)| ≤
      (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) * |w| := by
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hob := hI.approx w ⟨by linarith [(abs_le.1 hw).1], (abs_le.1 hw).2⟩
  have hT := l2Rem hw
  set R := ((c1 : ℝ) - 1 / L) + w * (((c2 : ℝ) + 1 / (2 * L)) +
      w * (((c3 : ℝ) - 1 / (3 * L)) + w * (1 / (4 * L) +
        w * (-1 / (5 * L) + w * (1 / (6 * L) + w * (-1 / (7 * L))))))) with hRd
  set S := w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 with hS
  have e : w * ((c1 : ℝ) + w * ((c2 : ℝ) + w * c3)) - Real.logb 2 (1 + w) =
      w * R - (Real.log (1 + w) - S) / L := by
    rw [Mathri.Real.logb2_eq, hS, hRd]; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have : |w| * |R| ≤ |w| * (3 / 4 / 2 ^ 27) := mul_le_mul_of_nonneg_left hob (abs_nonneg w)
  linarith only [this, hT]

/-! ## The tail and the kernel -/

/-- The error of `c1 + w·(c2 + w·c3)` by two FMAs, on real numbers. -/
private theorem l2qPoly_real {w c1 c2 c3 a2 a1 : ℝ} (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 1443 / 1000)
    (hc2 : |c2| ≤ 73 / 100) (hc3 : |c3| ≤ 49 / 100)
    (e2 : |a2 - (w * c3 + c2)| ≤ u * |w * c3 + c2| + η)
    (e1 : |a1 - (w * a2 + c1)| ≤ u * |w * a2 + c1| + η) :
    |a1 - (c1 + w * (c2 + w * c3))| ≤ 146 / 100 * u + 2 * η ∧ |a1| ≤ 145 / 100 := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at e1 e2 ⊢
  generalize η = E at hη0 hη1 e1 e2 ⊢
  have hw0 := abs_nonneg w
  have b2 : |w * c3 + c2| ≤ 7320 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hc3
    linarith only [this, hc2]
  have hu2 : 1 / 9007199254740992 * |w * c3 + c2| ≤ 1 / 9007199254740992 * (7320 / 10000) :=
    mul_le_mul_of_nonneg_left b2 (by norm_num)
  have ha2 : |a2| ≤ 7321 / 10000 := by
    have := abs_le_of_sub e2; linarith only [this, b2, hu2, hη1]
  have b1 : |w * a2 + c1| ≤ 1446 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw ha2
    linarith only [this, hc1]
  have hu1 : 1 / 9007199254740992 * |w * a2 + c1| ≤ 1 / 9007199254740992 * (1446 / 1000) :=
    mul_le_mul_of_nonneg_left b1 (by norm_num)
  have hd2 : |w * a2 - w * (w * c3 + c2)| ≤ 1 / 256 * (1 / 9007199254740992 * (7320 / 10000) + E) := by
    rw [← mul_sub]
    exact pm hw (by linarith only [e2, hu2])
  constructor
  · have e : a1 - (c1 + w * (c2 + w * c3)) = (a1 - (w * a2 + c1)) + (w * a2 - w * (w * c3 + c2)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, hu1, hd2, hη0]
  · have := abs_le_of_sub e1; linarith only [this, b1, hu1, hη1]

theorem cast_abs_le' {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- **The tail's promise**: within `2^-27·|w| + η` of `log2 (1 + w)`, before the last rounding. -/
private theorem l2qTail_ok {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) :
    L2TailOK (l2qTail q1 q2 q3) (1 / 2 ^ 27) := by
  intro w ll hwf hw hlf hll
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨hc1, hc2, hc3⟩ := hI.bnd
  have r1 := cast_abs_le' hc1
  have r2 := cast_abs_le' hc2
  have r3 := cast_abs_le' hc3
  push_cast at r1 r2 r3
  have b1 : |val (f64w q1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
  have b2 : |val (f64w q2)| ≤ 73 / 100 := by rw [v2]; exact r2
  have b3 : |val (f64w q3)| ≤ 49 / 100 := by rw [v3]; exact r3
  obtain ⟨g2, e2, a2⟩ := rn_fma hwf f3 f2 hw b3 b2 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rn_fma hwf g2 f1 hw a2 b1 (by norm_num)
  rw [v1, v2, v3] at *
  obtain ⟨hq, hqa⟩ := l2qPoly_real hw r1 r2 r3 e2 e1
  set q := ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (f64w q3) (f64w q2)) (f64w q1) with hqd
  obtain ⟨gt, et, -⟩ := rn_fma hwf g1 hlf hw hqa hll (by norm_num)
  have happ := l2qApprox hI hw
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hw0 := abs_nonneg (val w)
  -- `p = w·q`
  have hp : |val w * val q - Real.logb 2 (1 + val w)| ≤ 1 / 2 ^ 27 * |val w| + η := by
    have e : val w * val q - Real.logb 2 (1 + val w) =
        val w * (val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))) +
          (val w * ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3)) - Real.logb 2 (1 + val w)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |val w| * |val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))| ≤
        |val w| * (146 / 100 * u) + 1 / 256 * (2 * η) := by
      have := mul_le_mul_of_nonneg_left hq hw0
      have h2 : |val w| * (2 * η) ≤ 1 / 256 * (2 * η) := mul_le_mul_of_nonneg_right hw (by positivity)
      linarith only [this, h2]
    have hc : 146 / 100 * u + (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) ≤ 1 / 2 ^ 27 := by rw [u_eq]; norm_num
    have h3 : |val w| * (146 / 100 * u) + (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) * |val w| ≤
        1 / 2 ^ 27 * |val w| := by
      have := mul_le_mul_of_nonneg_right hc hw0
      linarith only [this]
    linarith only [h1, h3, happ, hη0]
  refine ⟨gt, ?_, val w * val q, hp.trans (le_add_η2 _), et⟩
  -- `|t| ≤ 1`
  have hb := abs_le_of_sub et
  have hpl : |val w * val q + val ll| ≤ 1 / 128 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hqa
    linarith only [this, hll]
  have hu : u * |val w * val q + val ll| ≤ 1 * (1 / 128) :=
    mul_le_mul (by rw [u_eq]; norm_num) hpl (abs_nonneg _) (by norm_num)
  have hη2 : η ≤ 1 / 2 := η_le.trans (by norm_num)
  exact hb.trans ((add_le_add hpl (add_le_add hu hη2)).trans (by norm_num))

/-- **The kernel** against `log2 x`: within `0.6·2^-26·|log2 x| + 8η`. -/
theorem l2qKer_spec {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) :
    Fin64 (l2qKerF W q1 q2 q3 x) ∧
      |val (l2qKerF W q1 q2 q3 x) - Real.logb 2 (F32.val x)| ≤
        6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 8 * η := by
  obtain ⟨hf, hb⟩ := l2KerG_spec htab (by norm_num) (by norm_num) (l2qTail_ok hI) hx hpos
  refine ⟨hf, hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)⟩
  rw [u_eq]
  split_ifs <;> norm_num

/-- **Faithful**, with no axiom. -/
private theorem l2qFn_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) :
    Log2Spec32 (l2qFn W q1 q2 q3 name).run 0 := by
  have hrun : (l2qFn W q1 q2 q3 name).run = l2Shell (l2qKerF W q1 q2 q3) [] :=
    funext (l2qFn_run W q1 q2 q3 name)
  rw [hrun]
  refine ⟨fun x hx hpos => l2Shell_faithful (e := 6 / 10 / 2 ^ 26) (by norm_num) logb2_ok
    (fun x hx hpos => l2qKer_spec htab hI hx hpos) hx hpos, l2Shell_ends _ []⟩

end Mathri.Log2
