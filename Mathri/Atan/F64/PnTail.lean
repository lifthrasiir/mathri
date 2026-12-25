/-
The tail of the binary64 `atan`, `asin` and `acos` pN programs (`Mathri.Atan.pnTail`), around a
polynomial evaluation `pe`: from `w`, `ku` and `(ch, cl)`,

    s = ch + ku,  e = (ch - s) + ku,  c = cl + e,  m = ku·w,  t = fma(m, pe(w), c),  s + t

is `RN(v)` with `v` within `(EP + (MP + EP)·(2u + u²/2))·|ku·w| + 2^-98` of
`ch + cl + ku + ku·w·P` (`pnTail_err`), when `pe(w)` is within `EP` of `P` and `|P| ≤ MP`, and
`ch - RN(ch + ku)` is exact (`sq_sub0`, `sq_sub1`): then `s + e = ch + ku` exactly (Fast2Sum).
It is the tail of `asin_p0` (`Mathri.Atan.sqTail`) without the square-root correction.
-/
module

public import Mathri.Atan.F64.P0.SqTail
public import Mathri.IR
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- The tail on the evaluation `pe` of the polynomial: with FMA (`nf = false`) or, without, the
product `m·pe(w)` rounded before the addition of `c` (`nf = true`). -/
def pnTailG (nf : Bool) (pe : Binary64 → Binary64) (w ku ch cl : Binary64) : Binary64 :=
  let s := ch + ku
  let e := ch - s + ku
  let c := cl + e
  let m := ku * w
  let t := if nf then m * pe w + c else ExecFloat.Binary.fma m (pe w) c
  s + t

/-- The tail with FMA. -/
abbrev pnTail : (Binary64 → Binary64) → Binary64 → Binary64 → Binary64 → Binary64 → Binary64 :=
  pnTailG false

/-- The tail on the program `pB` of the polynomial (a call `name`), on `[cl, ch, ku, w]`. -/
def pnTailGB (nf : Bool) (name : String) (pB : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .f64] .f64 :=
  -- [s, cl, ch, ku, w]
  .note (.rem "Tail of the pN programs: ch + cl + ku + ku*w*P(w). s + e = ch + ku exactly") <|
  .note (.rem "(Fast2Sum).") <|
  .let_ "s" (.add64 (v# 1) (v# 2))
  -- [e, s, cl, ch, ku, w]
  (.let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 3))
  -- [c, e, s, cl, ch, ku, w]
  (.let_ "c" (.add64 (v# 2) (v# 0))
  -- [m, c, e, s, cl, ch, ku, w]
  (.note (.rem "Result: s + (c + m*P(w)), with c the low parts and m = ku*w.") <|
  .let_ "m" (.mul64 (v# 5) (v# 6))
  -- [p, m, c, e, s, cl, ch, ku, w]
  (.let_ "p" (.call (ps := [.f64]) (params := ["w"]) name .hot pB (.tcons (v# 7) .tnil))
  -- [t, p, m, c, e, s, …]
  (.let_ "t" (if nf then .add64 (.mul64 (v# 1) (v# 0)) (v# 2) else .fma64 (v# 1) (v# 0) (v# 2))
  (.add64 (v# 5) (v# 0)))))))

/-- The tail as a call `name`, the polynomial as a call `pname`. -/
def pnTailGIR {Γ : List Ty} (nf : Bool) (name pname : String) (pB : Exp [.f64] .f64)
    (w ku ch cl : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["w", "ku", "ch", "cl"]) name .hot (pnTailGB nf pname pB)
    (.tcons w (.tcons ku (.tcons ch (.tcons cl .tnil))))

theorem pnTailGIR_eval (pool : Nat → Binary32) {Γ : List Ty} {nf : Bool} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (w ku ch cl : Exp Γ .f64) (ρ : Env Γ) :
    (pnTailGIR nf name pname pB w ku ch cl).evalP pool ρ =
      pnTailG nf pe (w.evalP pool ρ) (ku.evalP pool ρ) (ch.evalP pool ρ) (cl.evalP pool ρ) := by
  cases nf <;> simp only [pnTailGIR, pnTailGB, pnTailG, Exp.evalP] <;> rw [← hp] <;> rfl

/-- The tail with FMA, as a program. -/
abbrev pnTailB (name : String) (pB : Exp [.f64] .f64) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  pnTailGB false name pB

/-- The tail with FMA as a call `name`. -/
abbrev pnTailIR {Γ : List Ty} (name pname : String) (pB : Exp [.f64] .f64)
    (w ku ch cl : Exp Γ .f64) : Exp Γ .f64 :=
  pnTailGIR false name pname pB w ku ch cl

theorem pnTailIR_eval (pool : Nat → Binary32) {Γ : List Ty} {name pname : String}
    {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ w, pB.evalP pool (.cons w .nil) = pe w) (w ku ch cl : Exp Γ .f64) (ρ : Env Γ) :
    (pnTailIR name pname pB w ku ch cl).evalP pool ρ =
      pnTail pe (w.evalP pool ρ) (ku.evalP pool ρ) (ch.evalP pool ρ) (cl.evalP pool ρ) :=
  pnTailGIR_eval pool hp w ku ch cl ρ

/-! ## The error -/

/-- The tail's relative bound, `EP + (MP + EP)·(2u + u²/2)`. -/
noncomputable def pnK (EP MP : ℝ) : ℝ := EP + (MP + EP) * (2 / 2 ^ 53 + 1 / 2 ^ 105)

/-- **The tail on real numbers.** -/
theorem pn_tail_real {s e c m p t CH CL KU W P EP MP : ℝ} (hse : s + e = CH + KU)
    (he : |e| ≤ 1 / 2 ^ 50) (hcl : |CL| ≤ 1 / 2 ^ 52) (ec : SqRE c (CL + e)) (em : SqRE m (KU * W))
    (ep : |p - P| ≤ EP) (hP : |P| ≤ MP) (et : SqRE t (m * p + c)) (hEP : EP ≤ 1) (hMP : MP ≤ 2) :
    |s + t - (CH + CL + KU + KU * W * P)| ≤
      (EP + (MP + EP) * (2 / 2 ^ 53 + 1 / 2 ^ 105)) * |KU * W| + 1 / 2 ^ 98 := by
  set V := |KU * W| with hVd
  have hV0 : 0 ≤ V := abs_nonneg _
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans ep
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans hP
  have hVM : 0 ≤ V * MP := mul_nonneg hV0 hMP0
  have hVE : 0 ≤ V * EP := mul_nonneg hV0 hEP0
  have bc : |CL + e| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [hcl, he])
  obtain ⟨e1, b1⟩ := sq_err ec bc
  have hp' : |p| ≤ MP + EP := by have := abs_le_of_sub ep; linarith only [this, hP]
  have hm' : |m| ≤ V + 1 / 9007199254740992 * V + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em; linarith only [this, em]
  have hmp : |m * p - KU * W * P| ≤
      (1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP) + V * EP := by
    rw [show m * p - KU * W * P = (m - KU * W) * p + KU * W * (p - P) by ring]
    exact (abs_add_le _ _).trans (add_le_add (pm em hp') (pm (le_refl V) ep))
  have bt : |m * p + c| ≤ (V + 1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP) +
      ((1 / 2 ^ 52 + 1 / 2 ^ 50) + 1 / 9007199254740992 * (1 / 2 ^ 52 + 1 / 2 ^ 50) +
        1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add (pm hm' hp') b1)
  obtain ⟨e3, -⟩ := sq_err et bt
  have eT : s + t - (CH + CL + KU + KU * W * P) =
      (t - (m * p + c)) + (m * p - KU * W * P) + (c - (CL + e)) := by
    linear_combination hse
  rw [eT]
  have s1 := abs_add_le ((t - (m * p + c)) + (m * p - KU * W * P)) (c - (CL + e))
  have s2 := abs_add_le (t - (m * p + c)) (m * p - KU * W * P)
  linarith only [s1, s2, e3, hmp, e1, hV0, hVM, hVE, hEP, hMP, hEP0, hMP0]

set_option maxRecDepth 4000 in
/-- **The tail**: the result is `RN(v)`, `v` within `(EP + (MP + EP)·(2u + u²/2))·|ku·w| + 2^-98`
of `ch + cl + ku + ku·w·P`. -/
theorem pnTail_err {pe : Binary64 → Binary64} {w ku ch cl : Binary64} {P EP MP : ℝ}
    (fw : Fin64 w) (fku : Fin64 ku) (fch : Fin64 ch) (fcl : Fin64 cl) (hw : |val w| ≤ 1)
    (hku : |val ku| ≤ 1) (hch : |val ch| ≤ 4) (hcl : |val cl| ≤ 1 / 2 ^ 52)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    (fp : Fin64 (pe w)) (ep : |val (pe w) - P| ≤ EP) (hP : |P| ≤ MP) (hEP : EP ≤ 1)
    (hMP : MP ≤ 2) :
    Fin64 (pnTail pe w ku ch cl) ∧ ∃ v : ℝ, val (pnTail pe w ku ch cl) = Model.roundAt fmt v ∧
      |v - (val ch + val cl + val ku + val ku * val w * P)| ≤
        pnK EP MP * |val ku * val w| + 1 / 2 ^ 98 := by
  obtain ⟨fs, fe, hse, he⟩ := sq_f2s fch fku hch hku hsub
  obtain ⟨fc, ec, bc⟩ := rn_add fcl fe hcl he (by norm_num)
  obtain ⟨fm, em, bm⟩ := rn_mul fku fw hku hw (by norm_num)
  have bp : |val (pe w)| ≤ 3 := by have := abs_le_of_sub ep; linarith only [this, hP, hEP, hMP]
  obtain ⟨ft, et, bt⟩ := rn_fma fm fp fc bm bp bc (by norm_num)
  have hR := pn_tail_real hse he hcl (weaken_η ec) (weaken_η em) ep hP (weaken_η et) hEP hMP
  have bs : |val (ch + ku)| ≤ 11 := by
    have := (rn_add fch fku hch hku (by norm_num)).2.2
    linarith only [this]
  obtain ⟨fy, ey⟩ := add_ok fs ft (by
    have := abs_add_le (val (ch + ku)) (val (ExecFloat.Binary.fma (ku * w) (pe w)
      (cl + (ch - (ch + ku) + ku))))
    norm_num at bt
    linarith only [this, bs, bt])
  exact ⟨fy, _, ey, hR⟩

/-! ## The tail without FMA -/

/-- The error bound of the polynomial's evaluation that the tail needs: `EP` with FMA, and without,
`EP` less the error of the extra rounding of `m·p` (`(MP + EP)·2^-53`). -/
noncomputable def pnEP0 (nf : Bool) (EP MP : ℝ) : ℝ := cond nf (EP - (MP + EP) / 2 ^ 53) EP

/-- The polynomial's error bound `EP` is nonnegative when `|P| ≤ MP` and its evaluation is within
`pnEP0 nf EP MP` of `P`. -/
theorem pnEP_nonneg (nf : Bool) {EP MP : ℝ} (hMP : 0 ≤ MP) (h : 0 ≤ pnEP0 nf EP MP) :
    0 ≤ EP := by
  cases nf
  · exact h
  · simp only [pnEP0, Bool.cond_true] at h
    linarith only [h, hMP]

/-- **The tail without FMA on real numbers**: the product `m·p` is rounded to `q` before the
addition of `c`. The bound is `pn_tail_real`'s with `EP + (MP + EP)·2^-53` for `EP`. -/
theorem pn_tail_real_nf {s e c m p q t CH CL KU W P EP MP : ℝ} (hse : s + e = CH + KU)
    (he : |e| ≤ 1 / 2 ^ 50) (hcl : |CL| ≤ 1 / 2 ^ 52) (ec : SqRE c (CL + e)) (em : SqRE m (KU * W))
    (ep : |p - P| ≤ EP) (hP : |P| ≤ MP) (eq : SqRE q (m * p)) (et : SqRE t (q + c))
    (hEP : EP ≤ 1) (hMP : MP ≤ 2) :
    |s + t - (CH + CL + KU + KU * W * P)| ≤
      ((EP + (MP + EP) / 2 ^ 53) + (MP + (EP + (MP + EP) / 2 ^ 53)) * (2 / 2 ^ 53 + 1 / 2 ^ 105)) *
        |KU * W| + 1 / 2 ^ 98 := by
  set V := |KU * W| with hVd
  have hV0 : 0 ≤ V := abs_nonneg _
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans ep
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans hP
  have hVM : 0 ≤ V * MP := mul_nonneg hV0 hMP0
  have hVE : 0 ≤ V * EP := mul_nonneg hV0 hEP0
  have bc : |CL + e| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 50 :=
    (abs_add_le _ _).trans (by linarith only [hcl, he])
  obtain ⟨e1, b1⟩ := sq_err ec bc
  have hp' : |p| ≤ MP + EP := by have := abs_le_of_sub ep; linarith only [this, hP]
  have hm' : |m| ≤ V + 1 / 9007199254740992 * V + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em; linarith only [this, em]
  have hmp : |m * p - KU * W * P| ≤
      (1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP) + V * EP := by
    rw [show m * p - KU * W * P = (m - KU * W) * p + KU * W * (p - P) by ring]
    exact (abs_add_le _ _).trans (add_le_add (pm em hp') (pm (le_refl V) ep))
  have hmp0 : |m * p| ≤ (V + 1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP) := pm hm' hp'
  obtain ⟨e2, b2⟩ := sq_err eq hmp0
  have bt : |q + c| ≤
      ((V + 1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP) +
        1 / 9007199254740992 * ((V + 1 / 9007199254740992 * V + 1 / 2 ^ 200) * (MP + EP)) +
        1 / 2 ^ 200) +
      ((1 / 2 ^ 52 + 1 / 2 ^ 50) + 1 / 9007199254740992 * (1 / 2 ^ 52 + 1 / 2 ^ 50) +
        1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add b2 b1)
  obtain ⟨e3, -⟩ := sq_err et bt
  have eT : s + t - (CH + CL + KU + KU * W * P) =
      (t - (q + c)) + (q - m * p) + (m * p - KU * W * P) + (c - (CL + e)) := by
    linear_combination hse
  rw [eT]
  have s1 := abs_add_le (((t - (q + c)) + (q - m * p)) + (m * p - KU * W * P)) (c - (CL + e))
  have s2 := abs_add_le ((t - (q + c)) + (q - m * p)) (m * p - KU * W * P)
  have s3 := abs_add_le (t - (q + c)) (q - m * p)
  linarith only [s1, s2, s3, e1, e2, e3, hmp, hV0, hVM, hVE, hEP, hMP, hEP0, hMP0]

set_option maxRecDepth 4000 in
/-- **The tail** (`nf = false`: with FMA; `true`: without): the result is `RN(v)`, `v` within
`pnK EP MP·|ku·w| + 2^-98` of `ch + cl + ku + ku·w·P`, when the polynomial's evaluation is within
`pnEP0 nf EP MP` of `P`. -/
theorem pnTailG_err (nf : Bool) {pe : Binary64 → Binary64} {w ku ch cl : Binary64} {P EP MP : ℝ}
    (fw : Fin64 w) (fku : Fin64 ku) (fch : Fin64 ch) (fcl : Fin64 cl) (hw : |val w| ≤ 1)
    (hku : |val ku| ≤ 1) (hch : |val ch| ≤ 4) (hcl : |val cl| ≤ 1 / 2 ^ 52)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    (fp : Fin64 (pe w)) (ep : |val (pe w) - P| ≤ pnEP0 nf EP MP) (hP : |P| ≤ MP) (hEP : EP ≤ 1)
    (hMP : MP ≤ 2) :
    Fin64 (pnTailG nf pe w ku ch cl) ∧ ∃ v : ℝ, val (pnTailG nf pe w ku ch cl) =
        Model.roundAt fmt v ∧
      |v - (val ch + val cl + val ku + val ku * val w * P)| ≤
        pnK EP MP * |val ku * val w| + 1 / 2 ^ 98 := by
  cases nf
  · exact pnTail_err fw fku fch fcl hw hku hch hcl hsub fp ep hP hEP hMP
  · simp only [pnEP0, Bool.cond_true] at ep
    have hMP0 : 0 ≤ MP := (abs_nonneg _).trans hP
    have hEP0 : 0 ≤ EP := by
      have := (abs_nonneg _).trans ep
      linarith only [this, hMP0]
    obtain ⟨fs, fe, hse, he⟩ := sq_f2s fch fku hch hku hsub
    obtain ⟨fc, ec, bc⟩ := rn_add fcl fe hcl he (by norm_num)
    obtain ⟨fm, em, bm⟩ := rn_mul fku fw hku hw (by norm_num)
    have bp : |val (pe w)| ≤ 3 := by
      have := abs_le_of_sub ep; linarith only [this, hP, hEP, hMP, hEP0, hMP0]
    obtain ⟨fq, eq, bq⟩ := rn_mul fm fp bm bp (by norm_num)
    obtain ⟨ft, et, bt⟩ := rn_add fq fc bq bc (by norm_num)
    have hR := pn_tail_real_nf hse he hcl (weaken_η ec) (weaken_η em)
      (EP := EP - (MP + EP) / 2 ^ 53) ep hP (weaken_η eq) (weaken_η et)
      (by linarith only [hEP, hEP0, hMP0]) hMP
    have bs : |val (ch + ku)| ≤ 11 := by
      have := (rn_add fch fku hch hku (by norm_num)).2.2
      linarith only [this]
    obtain ⟨fy, ey⟩ := add_ok fs ft (by
      have := abs_add_le (val (ch + ku)) (val (ku * w * pe w + (cl + (ch - (ch + ku) + ku))))
      norm_num at bt
      linarith only [this, bs, bt])
    refine ⟨fy, _, ey, le_trans hR ?_⟩
    have hV0 : 0 ≤ |val ku * val w| := abs_nonneg _
    have hX : (EP - (MP + EP) / 2 ^ 53) + (MP + (EP - (MP + EP) / 2 ^ 53)) / 2 ^ 53 ≤ EP := by
      linarith only [hMP0, hEP0]
    have key : ((EP - (MP + EP) / 2 ^ 53) + (MP + (EP - (MP + EP) / 2 ^ 53)) / 2 ^ 53 +
        (MP + ((EP - (MP + EP) / 2 ^ 53) + (MP + (EP - (MP + EP) / 2 ^ 53)) / 2 ^ 53)) *
          (2 / 2 ^ 53 + 1 / 2 ^ 105)) ≤ pnK EP MP := by
      unfold pnK; linarith only [hX]
    have := mul_le_mul_of_nonneg_right key hV0
    linarith only [this]

/-! ## The last rounding -/

/-- The last rounding: within `B` of `f` before it, within `B + (|f| + B)·2^-53 + 2^-200` after. -/
theorem pn_round {y : Binary64} {v f B : ℝ} (hv : val y = Model.roundAt fmt v) (h : |v - f| ≤ B) :
    |val y - f| ≤ B + (|f| + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
  rw [hv]
  have hr := rn_err v
  have hb : |v| ≤ |f| + B := by have := abs_le_of_sub h; linarith only [this]
  have s := abs_add_le (Model.roundAt fmt v - v) (v - f)
  rw [show Model.roundAt fmt v - v + (v - f) = Model.roundAt fmt v - f by ring] at s
  have : |v| / 2 ^ 53 ≤ (|f| + B) / 2 ^ 53 := div_le_div_of_nonneg_right hb (by norm_num)
  linarith only [s, hr, h, this]

/-- **Relative**: within `D·f + 2^-96` before the last rounding, `f ≥ 2^-28`, gives `2^p` ulp
when `D + 2^-52 ≤ 2^p·2^-53`. -/
theorem pn_fin_rel {y : Binary64} {v f D : ℝ} {p : ℤ} (hv : val y = Model.roundAt fmt v)
    (h : |v - f| ≤ D * f + 1 / 2 ^ 96) (hf : 1 / 2 ^ 28 ≤ f) (hD : D ≤ 1 / 2 ^ 20)
    (hp : D + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53) : |val y - f| ≤ 2 ^ p * ulp f := by
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf
  have h96 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 2 ^ 68 * f := by
    have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 68)
    linarith only [this]
  have hr := pn_round hv h
  rw [abs_of_nonneg hf0] at hr
  have hDf : D * f ≤ 1 / 2 ^ 20 * f := mul_le_mul_of_nonneg_right hD hf0
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 150 * f := by
    have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 150)
    linarith only [this]
  have hu := ulp_ge f
  rw [abs_of_nonneg hf0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have h2p : (0 : ℝ) ≤ 2 ^ p := zpow_nonneg (by norm_num) _
  have k1 := mul_le_mul_of_nonneg_right hp hf0
  have k2 := mul_le_mul_of_nonneg_left hu h2p
  have e1 : (D + 1 / 2 ^ 52) * f = D * f + 1 / 2 ^ 52 * f := by ring
  have e2 : 2 ^ p / 2 ^ 53 * f = 2 ^ p * (1 / 2 ^ 53 * f) := by ring
  linarith only [hr, hDf, h96, h200, hf0, k1, k2, e1, e2]

/-- **Absolute**: within `B` before the last rounding, `|f| ≤ F`, `ulp f ≥ c`, gives `2^p` ulp
when `B + (F + B)·2^-53 + 2^-200 ≤ 2^p·c`. -/
theorem pn_fin_abs {y : Binary64} {v f B c F : ℝ} {p : ℤ} (hv : val y = Model.roundAt fmt v)
    (h : |v - f| ≤ B) (hu : c ≤ ulp f) (hF : |f| ≤ F)
    (hc : B + (F + B) / 2 ^ 53 + 1 / 2 ^ 200 ≤ 2 ^ p * c) : |val y - f| ≤ 2 ^ p * ulp f := by
  have hr := pn_round hv h
  have h2p : (0 : ℝ) ≤ 2 ^ p := zpow_nonneg (by norm_num) _
  have k := mul_le_mul_of_nonneg_left hu h2p
  have : (|f| + B) / 2 ^ 53 ≤ (F + B) / 2 ^ 53 :=
    div_le_div_of_nonneg_right (by linarith only [hF]) (by norm_num)
  linarith only [hr, k, hc, this]

end Mathri.Atan
