/-
**`asinCellFn` and `acosCellFn` are rounded**, or NaN, in round-down, round-up and round-toward-zero
(`asinCell_spec`, `acosCell_spec`), for `Mathri.AltDir64`.
-/
module

public import Mathri.Atan.F64.AnyMode.CellFn
public import Mathri.Atan.F64.AnyMode.CellKer
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Spec
public import Mathri.Promise.AltDir64
import Mathri.Atan.F64.AnyMode.CellCert
import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.SpecWord
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Exact
import Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.Atan.Cell

open Mathri.IR Mathri.F64 Mathri.Atan.Geo Mathri.ArcGeo Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (quickShellF)
open Mathri.Exp (quickShell_ge)
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The test, as a program -/

/-- What the test allows. -/
noncomputable def tolM (m : Mode) (co : Bool) (s L : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (absW64 L) (d64 wK1)
    (if co then d64 wK0c else ExecFloat.Binary.mul (absW64 s) (d64 wK0) m) m

/-- `tryMIR`. -/
noncomputable def tryM (m : Mode) (co : Bool) (s L z : Binary64) : Binary64 :=
  let e := tolM m co s L
  let lb := ExecFloat.Binary.add s (ExecFloat.Binary.sub L e m) m
  let ub := ExecFloat.Binary.add s (ExecFloat.Binary.add L e m) m
  if bits64 lb = bits64 ub then lb else z

theorem tryMIR_evalM {Γ : List Ty} (m : Mode) (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String)
    (ρ : Env Γ) :
    (tryMIR co s L x slow cold).evalM m pool ρ = tryM m co (ρ.get s) (ρ.get L) (slow.runM m (ρ.get x)) := by
  unfold tryMIR tryM tolM absIR absW64
  cases co
  · simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; rfl
  · simp only [Exp.evalM, Env.get, ↓reduceIte, decide_eq_true_eq]; rfl

private theorem wK1_spec : Fin64 (d64 wK1) ∧ val (d64 wK1) = 145 / 10 / 2 ^ 53 := by
  have a := of_decodes (w := wK1) (q := 145 / 10 / 2 ^ 53) (by decide +kernel)
  exact ⟨a.1, by rw [a.2]; norm_num⟩

theorem weakM (m : Mode) (z : ℝ) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 200 := by
  have := rndM200 m z; norm_num at this ⊢; exact this

theorem big20 {v : ℝ} (h : |v| ≤ 2 ^ 20) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- **What the test allows exceeds the error of `s + L`** and the roundings of the tests. -/
theorem tolM_spec (m : Mode) (co : Bool) {s L : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (hs0 : co = true ∨ 1 / 2 ^ 70 ≤ |val s|)
    (hE : |val s + val L - f| ≤ 1223 / 100 / 2 ^ 53 * |val L| +
      if co then 9 / 10 / 2 ^ 61 else 9 / 10 / 2 ^ 60 * |val s|) :
    Fin64 (tolM m co s L) ∧ 0 ≤ val (tolM m co s L) ∧ val (tolM m co s L) ≤ 1 / 2 ^ 40 ∧
      |val s + val L - f| + 1 / 2 ^ 52 * (101 / 100 * |val L| + 4 * val (tolM m co s L)) + 1 / 2 ^ 100 * |val s| +
        1 / 2 ^ 190 ≤ val (tolM m co s L) := by
  obtain ⟨-, ⟨f0, v0⟩, ⟨fc, vc⟩⟩ := wK_spec
  obtain ⟨f1, v1⟩ := wK1_spec
  obtain ⟨fa, va⟩ := absW64_spec fL
  obtain ⟨fb, vb⟩ := absW64_spec fs
  have l0 := abs_nonneg (val L)
  have s0 := abs_nonneg (val s)
  unfold tolM
  cases co
  · simp only [Bool.false_eq_true, ↓reduceIte, false_or] at hE hs0 ⊢
    obtain ⟨fm, vm⟩ := mulM_spec m fb f0 (big20 (by
      rw [vb, v0, abs_of_nonneg (by positivity)]; linarith only [hs]))
    have em := weakM m (val (absW64 s) * val (d64 wK0))
    rw [← vm, vb, v0, abs_of_nonneg (by positivity : 0 ≤ |val s| * (1 / 2 ^ 60))] at em
    obtain ⟨m1, m2⟩ := abs_le.1 em
    set mm := ExecFloat.Binary.mul (absW64 s) (d64 wK0) m
    have h0 : 0 ≤ |val L| * (145 / 10 / 2 ^ 53) + val mm := by linarith only [m1, l0, hs0]
    obtain ⟨fe, ve⟩ := fmaM_val m fa f1 fm (big20 (by rw [va, v1, abs_of_nonneg h0]; linarith only [hL, m2, hs]))
    have ee := weakM m (val (absW64 L) * val (d64 wK1) + val mm)
    rw [← ve, va, v1, abs_of_nonneg h0] at ee
    obtain ⟨g1, g2⟩ := abs_le.1 ee
    exact ⟨fe, by linarith only [g1, l0, m1, hs0], by linarith only [g2, hL, m2, hs],
      by linarith only [hE, g1, g2, l0, m1, m2, hs0, hL, hs]⟩
  · simp only [↓reduceIte] at hE ⊢
    have h0 : 0 ≤ |val L| * (145 / 10 / 2 ^ 53) + 1 / 2 ^ 61 := by positivity
    obtain ⟨fe, ve⟩ := fmaM_val m fa f1 fc (big20 (by rw [va, v1, vc, abs_of_nonneg h0]; linarith only [hL]))
    have ee := weakM m (val (absW64 L) * val (d64 wK1) + val (d64 wK0c))
    rw [← ve, va, v1, vc, abs_of_nonneg h0] at ee
    obtain ⟨g1, g2⟩ := abs_le.1 ee
    exact ⟨fe, by linarith only [g1, l0], by linarith only [g2, hL], by linarith only [hE, g1, g2, l0, hL, hs]⟩

/-- **The test accepts only the value rounded in the mode `m`.** -/
private theorem tryM_spec (m : Mode) (co : Bool) {s L z : Binary64} {f : ℝ} (fs : Fin64 s) (fL : Fin64 L)
    (hs : |val s| ≤ 8) (hL : |val L| ≤ 1) (hs0 : co = true ∨ 1 / 2 ^ 70 ≤ |val s|) (hf0 : 1 / 2 ^ 80 ≤ |f|)
    (hE : |val s + val L - f| ≤ 1223 / 100 / 2 ^ 53 * |val L| +
      if co then 9 / 10 / 2 ^ 61 else 9 / 10 / 2 ^ 60 * |val s|) :
    tryM m co s L z = z ∨ IsRound m f (tryM m co s L z) := by
  unfold tryM
  dsimp only
  split_ifs with h
  swap; · exact .inl rfl
  right
  have hb := congrArg BitVec.toNat h
  rw [sp64_bits, sp64_bits] at hb
  obtain ⟨fe, e0, e1, E⟩ := tolM_spec m co fs fL hs hL hs0 hE
  refine testM m fs fL fe hs hL ?_ hf0 ?_ hb <;> rw [abs_of_nonneg e0]
  · linarith only [e1]
  · linarith only [E, e0, abs_nonneg (val s), abs_nonneg (val L)]

/-! ## The programs -/

/-- The kernel's continuation runs on the environment after the operations. -/
theorem kerIR_evalM {cs : List Col} {os : List SL.Op} {t : Ty} (m : Mode)
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 1))) t) (x : Binary64) :
    ∃ τ : Env (SL.Ctx [.u32, .f64, .f64] (SL.bump cs.length 1)),
      (kerIR true cs os k).evalM m pool (.cons x .nil) = k.evalM m pool (SL.runEnvM m os _ τ) ∧
      SL.vals _ τ = inputsF m cs x := by
  obtain ⟨τ, h1, h2⟩ := loadIR_evalM m (rowJ true (uFM m x))
    (.cons (uFM m x) (.cons x .nil)) cs 1 (.note polyNote (SL.compile os _ k))
    (Env.cons x (Env.cons (rowJ true (uFM m x)) (.cons (uFM m x) (.cons x .nil)))) (i := 0) (ext_one _ _ _)
  refine ⟨τ, ?_, h2⟩
  rw [← SL.compile_evalM]
  refine Eq.trans ?_ h1
  rfl

/-- The kernel and its test, as a function. -/
noncomputable def cellM (m : Mode) (co : Bool) (T U : List (BitVec 64)) (z x : Binary64) : Binary64 :=
  let vs := SL.runM m (if co then ops9c else ops9) (inputsF m (cols9 T U) x)
  tryM m co (vs.getD (iS co) (SL.word 0)) (vs.getD 0 (SL.word 0)) z

theorem runM_last9 (m : Mode) (cs : List Binary64) (x : Binary64) (h : cs.length = 11) :
    (SL.runM m ops9 (cs ++ [x])).getD 26 (SL.word 0) = x := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem runM_last9c (m : Mode) (cs : List Binary64) (x : Binary64) (h : cs.length = 11) :
    (SL.runM m ops9c (cs ++ [x])).getD 30 (SL.word 0) = x := by
  match cs, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

private theorem try27 {Γ : List Ty} (m : Mode) (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 27)) {vs : List Binary64} (h : SL.vals 27 σ = vs) :
    (tryMIR (Γ := SL.Ctx Γ 27) co (nth 24 2) (nth 26 0) (nth 0 26) slow cold).evalM m pool σ =
      tryM m co (vs.getD 2 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.runM m (vs.getD 26 (SL.word 0))) := by
  rw [tryMIR_evalM, ← h]
  exact congr (congrArg₂ (tryM m co) (nth_get 24 2 σ) (nth_get 26 0 σ)) (congrArg (slow.runM m) (nth_get 0 26 σ))

private theorem try31 {Γ : List Ty} (m : Mode) (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 31)) {vs : List Binary64} (h : SL.vals 31 σ = vs) :
    (tryMIR (Γ := SL.Ctx Γ 31) co (nth 26 4) (nth 30 0) (nth 0 30) slow cold).evalM m pool σ =
      tryM m co (vs.getD 4 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.runM m (vs.getD 30 (SL.word 0))) := by
  rw [tryMIR_evalM, ← h]
  exact congr (congrArg₂ (tryM m co) (nth_get 26 4 σ) (nth_get 30 0 σ)) (congrArg (slow.runM m) (nth_get 0 30 σ))

private theorem kerMIR_evalM (m : Mode) (co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String)
    (x : Binary64) :
    (kerMIR co T U slow cold).evalM m pool (.cons x .nil) = cellM m co T U (slow.runM m x) x := by
  have hl : ((cols9 T U).map (·.at (rowJ true (uFM m x)))).reverse.length = 11 := by simp [cols9]
  cases co
  · obtain ⟨τ, h1, h2⟩ := kerIR_evalM (cs := cols9 T U) (os := ops9) m
      (tryMIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold) x
    refine h1.trans ((try27 m _ slow cold _ ((SL.vals_runEnvM m ops9 _ τ).trans
      (congrArg (SL.runM m ops9) h2))).trans ?_)
    unfold inputsF
    rw [runM_last9 m _ x hl]
    rfl
  · obtain ⟨τ, h1, h2⟩ := kerIR_evalM (cs := cols9 T U) (os := ops9c) m
      (tryMIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold) x
    refine h1.trans ((try31 m _ slow cold _ ((SL.vals_runEnvM m ops9c _ τ).trans
      (congrArg (SL.runM m ops9c) h2))).trans ?_)
    unfold inputsF
    rw [runM_last9c m _ x hl]
    rfl

private theorem cellFn_runM (m : Mode) (co : Bool) {lo hi lo' : BitVec 64} (hl : lo'.toNat ≤ lo.toNat)
    (hlh : lo.toNat ≤ hi.toNat) (e : Exp [.f64] .f64) (slow : Fn1D)
    (cold name : String) (x : Binary64) :
    (cellFn co lo hi lo' e slow cold name).runM m x =
      quickShellF lo hi (cellM m co F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U (slow.runM m x))
        (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          lo'.toNat then e.evalM m pool (.cons x .nil) else slow.runM m x) x := by
  unfold cellFn Fn1D.runM quickShellF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [kerMIR_evalM]
  split_ifs with h1 h2 <;> first | rfl | exact absurd h2 (F64.AnyMode.NoFma.Pn.not_in_of_lt hl hlh h1)

/-! ## Tiny arguments -/

private theorem wT_spec : Fin64 (d64 wTiny54) ∧ val (d64 wTiny54) = 1 / 2 ^ 54 := by
  have a := of_decodes (w := wTiny54) (q := 1 / 2 ^ 54) (by decide +kernel)
  exact ⟨a.1, by rw [a.2]; norm_num⟩

private theorem tiny_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2 ^ 27) :
    t < Real.arcsin t ∧ Real.arcsin t ≤ t + t / 2 ^ 54 := by
  have hpi := Real.pi_gt_three
  constructor
  · have := Real.sin_lt h0
    have k := Real.strictMonoOn_arcsin ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
      ⟨by linarith only [h0], by linarith only [h1]⟩ this
    rwa [Real.arcsin_sin (by linarith only [h0, hpi]) (by linarith only [h1, hpi])] at k
  · have a := (abs_le.1 (sq_approx (z := t) (by rw [abs_of_pos h0]; linarith only [h1]))).2
    rw [abs_of_pos h0] at a
    have q : t ^ 2 ≤ 1 / 2 ^ 54 := by
      have := mul_le_mul h1 h1 h0.le (by norm_num); rw [← sq] at this; norm_num at this ⊢; exact this
    have p := (abs_le.1 (sqP_le (sq_nonneg t) (q.trans (by norm_num)))).2
    have c : t ^ 3 * Mathri.Sinh.hb F64.P0.SqData.sqP (t ^ 2) ≤ t * (1 / 2 ^ 54 * (19 / 100)) := by
      rw [show t ^ 3 = t * t ^ 2 by ring, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      exact (mul_le_mul_of_nonneg_left p (sq_nonneg t)).trans
        (mul_le_mul_of_nonneg_right q (by norm_num))
    linarith only [a, c, h0]

/-- **`x + 2^-54·x`, rounded, is `asin x`, rounded**, for `0 < |x| ≤ 2^-27`. -/
private theorem tiny_round {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (x0 : val x ≠ 0) (h1 : |val x| ≤ 1 / 2 ^ 27) :
    IsRound m (Real.arcsin (val x)) (ExecFloat.Binary.fma x (d64 wTiny54) x m) := by
  obtain ⟨fw, vw⟩ := wT_spec
  have ha := abs_pos.2 x0
  obtain ⟨f, v⟩ := fmaM_val m fx fw fx (big20 (by
    rw [vw]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 54)]; linarith only [h1, ha]))
  rw [vw] at v
  set u := val x * (1 / 2 ^ 54) + val x with hu
  set a := Real.arcsin (val x)
  -- both are beyond `x`, by at most `|x|/2^54`
  have key : (0 < val x ∧ val x < a ∧ a ≤ val x + |val x| / 2 ^ 54) ∨
      (val x < 0 ∧ a < val x ∧ val x - |val x| / 2 ^ 54 ≤ a) := by
    rcases lt_or_gt_of_ne x0 with n | p
    · rw [abs_of_neg n] at h1
      obtain ⟨b1, b2⟩ := tiny_pos (neg_pos.2 n) h1
      rw [Real.arcsin_neg] at b1 b2
      exact .inr ⟨n, by linarith only [b1], by rw [abs_of_neg n]; linarith only [b2]⟩
    · rw [abs_of_pos p] at h1
      obtain ⟨b1, b2⟩ := tiny_pos p h1
      exact .inl ⟨p, b1, by rw [abs_of_pos p]; exact b2⟩
  have gx := onGrid_val fx
  have gap : ∀ g, OnGrid g → min u a ≤ g → g ≤ max u a → False := by
    intro g hg h2 h3
    rcases key with ⟨p, k1, k2⟩ | ⟨n, k1, k2⟩
    · have hux : val x < u := by rw [hu]; linarith only [p]
      have l := (lt_min hux k1).trans_le h2
      have r := h3.trans (max_le (by rw [hu, abs_of_pos p]; linarith only []) k2)
      have d := grid_dist gx hg x0 l.ne'
      rw [abs_of_pos (sub_pos.2 l)] at d
      linarith only [d, r, ha]
    · have hux : u < val x := by rw [hu]; linarith only [n]
      have l := h3.trans_lt (max_lt hux k1)
      have r := (le_min (by rw [hu, abs_of_neg n]; linarith only []) k2).trans h2
      have d := grid_dist gx hg x0 l.ne
      rw [abs_of_neg (sub_neg.2 l)] at d
      linarith only [d, r, ha]
  have e : Model.roundAt fmt u m = Model.roundAt fmt a m := roundAtM_gap hm gap
  have er := weakM m u
  have hua : |u| ≤ 1 := by
    rw [hu]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 54)]; linarith only [h1, ha]
  have hb : |Model.roundAt fmt a m| ≤ maxR := by
    rw [← e]
    have := abs_le_of_sub er
    have one : (2 : ℝ) ≤ maxR := by
      rw [maxR, posMax_eq]
      calc (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
            rw [show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num, ← zpow_mul]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := by norm_num
    linarith only [this, hua, one]
  have hne : Model.roundAt fmt a m ≠ 0 := by
    rcases key with ⟨p, k1, -⟩ | ⟨n, k1, -⟩
    · have := Model.roundAt_mono fmt k1.le m
      rw [roundAtM_of_onGrid m gx] at this
      exact (p.trans_le this).ne'
    · have := Model.roundAt_mono fmt k1.le m
      rw [roundAtM_of_onGrid m gx] at this
      exact (this.trans_lt n).ne
  unfold IsRound
  rw [ite_eq_left hb]
  exact ⟨f, by rw [v, e], fun h => absurd h hne⟩

/-- `x + 2^-54·x` is `x` for the two zeros. -/
private theorem tiny_zero (m : Mode) {x : Binary64} (fx : Fin64 x) (x0 : val x = 0) :
    ExecFloat.Binary.fma x (d64 wTiny54) x m = x := by
  have h := sp64_zero fx x0
  have hlt := toNatBits_lt64 x
  have e : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits (2 ^ 63) := by
    rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega) with h | h
    · exact .inl (by rw [← h, ExecFloat.Binary.ofNatBits_toNatBits])
    · exact .inr (by rw [← h, ExecFloat.Binary.ofNatBits_toNatBits])
  rcases e with rfl | rfl <;> cases m <;> decide +kernel

/-! ## The functions -/

theorem hi_word : wordAbs wHiS.toNat = 16351 / 16384 := by
  change wordAbs 0x3fefef8000000000 = _; unfold wordAbs; norm_num

theorem in_range {x : Binary64} (h2 : |val x| < 16351 / 16384) :
    |val x| ≤ 1 ∧ val x ^ 2 ≤ xMax true := by
  refine ⟨h2.le.trans (by norm_num), ?_⟩
  simp only [xMax, ↓reduceIte]
  rw [← sq_abs]
  have := mul_self_le_mul_self (abs_nonneg _) h2.le
  rw [← sq] at this; norm_num at this ⊢; linarith only [this]

theorem asin_big {t : ℝ} (h1 : |t| ≤ 1) (a1 : 1 / 2 ^ 26 ≤ |t|) : 1 / 2 ^ 80 ≤ |Real.arcsin t| := by
  have l0 := abs_nonneg t
  have k : |t| ≤ |Real.arcsin t| := by
    have g : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r ≤ Real.arcsin r := fun r t0 t1 => by
      have := Real.sin_le (Real.arcsin_nonneg.2 t0)
      rwa [Real.sin_arcsin (by linarith only [t0]) t1] at this
    rcases le_total 0 t with p | n
    · rw [abs_of_nonneg p] at h1 ⊢; exact (g _ p h1).trans (le_abs_self _)
    · rw [abs_of_nonpos n] at h1 ⊢
      have := g (-t) (neg_nonneg.2 n) h1
      rw [Real.arcsin_neg] at this; exact this.trans (neg_le_abs _)
  exact le_trans (by linarith only [a1]) k

theorem acos_big {t : ℝ} (h1 : |t| ≤ 1) (a2 : |t| < 16351 / 16384) : 1 / 2 ^ 80 ≤ |Real.arccos t| := by
  have f0 := Real.arccos_nonneg t
  rw [abs_of_nonneg f0]
  obtain ⟨b3, b4⟩ := abs_le.1 h1
  have k := Real.one_sub_sq_div_two_le_cos (x := Real.arccos t)
  rw [Real.cos_arccos b3 b4] at k
  by_contra hn
  have := mul_self_lt_mul_self f0 (not_le.1 hn)
  have := (le_abs_self t).trans_lt a2
  nlinarith only [this, k, ‹Real.arccos t * Real.arccos t < _›]

private theorem acos_tiny {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (small : |val x| < 1 / 2 ^ 55) : IsRound m (Real.arccos (val x)) (acosTinyM.evalM m pool (.cons x .nil)) := by
  change IsRound m _ (ExecFloat.Binary.add (d64 wPI2h) (d64 wPI2l) m)
  obtain ⟨fh, vh⟩ := sp64_PI2h
  obtain ⟨fl, vl⟩ := sp64_PI2l
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fy, vy⟩ := addM_spec m fh fl (le_trans (by rw [vh, vl]; norm_num) big)
  have X := abs_lt.1 small
  have P := abs_le.1 sp64_pi2.1
  have A := abs_le.1 (fk_asin_small (show |val x| ≤ 1 / 2 ^ 26 from small.le.trans (by norm_num)))
  have ax : 3 / 4 * (|val x| / 2 ^ 54) ≤ 1 / 2 ^ 101 := by
    have := div_le_div_of_nonneg_right small.le (by positivity : (0 : ℝ) ≤ 2 ^ 54)
    norm_num at this ⊢; linarith only [this]
  have V : Real.arccos (val x) = Real.pi / 2 - Real.arcsin (val x) := Real.arccos_eq_pi_div_two_sub_arcsin _
  have k0 : ((7074237752028440 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) = val (d64 wPI2h) := by rw [vh]; norm_num
  have k1 : (((7074237752028440 : ℤ) : ℝ) + 1) * 2 ^ (-52 : ℤ) = val (d64 wPI2h) + 1 / 2 ^ 52 := by
    rw [vh]; norm_num
  have q6 : (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 101 + 1 / 2 ^ 90 < 4967757600021511 / 2 ^ 106 := by norm_num
  have q7 : (4967757600021511 : ℝ) / 2 ^ 106 + 1 / 2 ^ 55 + 1 / 2 ^ 101 + 1 / 2 ^ 90 < 1 / 2 ^ 52 := by
    norm_num
  have v1 : val (d64 wPI2h) < Real.arccos (val x) := by
    rw [V]; linarith only [P.1, P.2, A.1, A.2, ax, X.1, X.2, vl, q6]
  have v2 : Real.arccos (val x) < val (d64 wPI2h) + 1 / 2 ^ 52 := by
    rw [V]; linarith only [P.1, P.2, A.1, A.2, ax, X.1, X.2, vl, q7]
  have H : (1 : ℝ) / 4 ≤ val (d64 wPI2h) ∧ val (d64 wPI2h) + 1 / 2 ^ 52 ≤ 2 := by
    rw [vh]; constructor <;> norm_num
  exact (gap_isRound hm fy vy 7074237752028440 (-52) (by norm_num) (by rw [k0]; exact v1)
    (by rw [k1]; exact v2) (by rw [k0, vl]; exact lt_add_of_pos_right _ (by norm_num))
    (by rw [k1, vl]; exact add_lt_add_right (by norm_num) _) (le_trans H.1 v1.le) (v2.le.trans H.2)).1

/-- The value of `asin` that no rounding says: `x` for a zero. -/
def asinZero (x : Binary64) : Option Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat = 0 then some x else none

private theorem asin_ok {m : Mode} {x y : Binary64} (h : IsRound m (Real.arcsin (val x)) y) :
    AltDirOK (asinZero x) m (Real.arcsin (val x)) y := .of (.inl h)

private theorem asin_tiny {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (h : alt64Cond wAmLo x) :
    AltDirOK (asinZero x) m (Real.arcsin (val x)) (tinyIR.evalM m pool (.cons x .nil)) := by
  have small := (am_lo_cond fx).1 h
  have et : tinyIR.evalM m pool (.cons x .nil) = ExecFloat.Binary.fma x (d64 wTiny54) x m := rfl
  rw [et]
  by_cases x0 : val x = 0
  · rw [tiny_zero m fx x0]
    refine .of (.inr ?_)
    unfold asinZero
    rw [word64_abs_toNat, sp64_zero fx x0]; rfl
  · exact asin_ok (tiny_round hm fx x0 small.le)

/-- **The SPMD `asin`**, rounded or NaN, for `|x| < 1`. -/
theorem asinV_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    (asinVFn name).runM m x = altNaN64 ∨
      AltDirOK (asinZero x) m (Real.arcsin (val x)) ((asinVFn name).runM m x) := by
  have e : (asinVFn name).runM m x = if alt64Cond wAmLo x then tinyIR.evalM m pool (.cons x .nil)
      else (asinCRFn name).runM m x := by
    unfold asinVFn Fn1D.runM alt64Cond
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rw [e]
  split_ifs with h
  · exact .inr (asin_tiny hm (ar_hi_cond hc).1 h)
  · rw [asinCRFn_runM]; exact (asinCR_spec m h hc).imp_right asin_ok

/-- **`asin`**, rounded or NaN, for `|x| < 1`. -/
theorem asinCell_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    (asinCellFn name).runM m x = altNaN64 ∨
      AltDirOK (asinZero x) m (Real.arcsin (val x)) ((asinCellFn name).runM m x) := by
  obtain ⟨fx, hhi⟩ := ar_hi_cond hc
  unfold asinCellFn
  rw [cellFn_runM m _ (by decide) (by decide)]
  have slow : ¬ alt64Cond wAmLo x →
      (asinCRFn "mathri_asin_dd_any").runM m x = altNaN64 ∨
        IsRound m (Real.arcsin (val x)) ((asinCRFn "mathri_asin_dd_any").runM m x) := fun hl => by
    rw [asinCRFn_runM]; exact asinCR_spec m hl hc
  rcases quickShell_ge (lo := wLoS) (hi := wHiS) (Lo := 1 / 2 ^ 26) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3e50000000000000 = _; unfold wordAbs; norm_num) hi_word
    (cellM m false F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U ((asinCRFn "mathri_asin_dd_any").runM m x))
    (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wAmLo.toNat then tinyIR.evalM m pool (.cons x .nil) else (asinCRFn "mathri_asin_dd_any").runM m x) x
    with ⟨-, a1, a2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range a2
    have hl : ¬ alt64Cond wAmLo x := fun h => by
      have := (am_lo_cond fx).1 h
      norm_num at this a1; linarith only [this, a1]
    obtain ⟨f1, f2, b1, b2, b3, E⟩ := ker9M m (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok F64.AnyMode.CellCert.ok fx h1
      (le_trans (by norm_num) a1) hx
    have hf0 := asin_big h1 a1
    have t := tryM_spec m false (z := (asinCRFn "mathri_asin_dd_any").runM m x) f1 f2 b1 b2 (.inr b3) hf0
      (by simpa using E)
    change cellM m false _ _ _ x = _ ∨ _ at *
    rcases t with t | t
    · have t' : cellM m false F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U
        ((asinCRFn "mathri_asin_dd_any").runM m x) x = (asinCRFn "mathri_asin_dd_any").runM m x := t
      rw [t']; exact (slow hl).imp_right asin_ok
    · exact .inr (asin_ok t)
  · split_ifs with h
    · exact .inr (asin_tiny hm fx h)
    · exact (slow h).imp_right asin_ok

/-- **`acos`**, rounded or NaN, for `|x| < 1`. -/
theorem acosCell_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hc : alt64Cond wArHi x) :
    (acosCellFn name).runM m x = altNaN64 ∨
      IsRound m (Real.arccos (val x)) ((acosCellFn name).runM m x) := by
  obtain ⟨fx, hhi⟩ := ar_hi_cond hc
  unfold acosCellFn
  rw [cellFn_runM m _ (by decide) (by decide)]
  have slow : (acosCRFn "mathri_acos_dd_any").runM m x = altNaN64 ∨
      IsRound m (Real.arccos (val x)) ((acosCRFn "mathri_acos_dd_any").runM m x) := by
    rw [acosCRFn_runM]; exact acosCR_spec m hc
  rcases quickShell_ge (lo := wLoC) (hi := wHiS) (Lo := 1 / 2 ^ 55) (by decide) (by decide) (by decide)
    (by change wordAbs 0x3c80000000000000 = _; unfold wordAbs; norm_num) hi_word
    (cellM m true F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U ((acosCRFn "mathri_acos_dd_any").runM m x))
    (fun x => if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      wLoC.toNat then acosTinyM.evalM m pool (.cons x .nil) else (acosCRFn "mathri_acos_dd_any").runM m x) x
    with ⟨-, a1, a2, e⟩ | e <;> rw [e]
  · obtain ⟨h1, hx⟩ := in_range a2
    obtain ⟨f1, f2, b1, b2, E⟩ := ker9cM m (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok F64.AnyMode.CellCert.okc fx h1
      (le_trans (by norm_num) a1) hx
    have hf0 := acos_big h1 a2
    have t := tryM_spec m true (z := (acosCRFn "mathri_acos_dd_any").runM m x) f1 f2 b1 b2 (.inl rfl) hf0
      (by simpa using E)
    rcases t with t | t
    · have t' : cellM m true F64.CR.GeoAsinData.T F64.CR.GeoAsinData.U
        ((acosCRFn "mathri_acos_dd_any").runM m x) x = (acosCRFn "mathri_acos_dd_any").runM m x := t
      rw [t']; exact slow
    · exact .inr t
  · split_ifs with h
    · have small : |val x| < 1 / 2 ^ 55 := by
        rw [word64_abs_toNat] at h
        have := (word_cmp fx (c := 0x3c80000000000000) (by norm_num)).1 h
        rwa [sp64_wa_ac] at this
      exact .inr (acos_tiny hm small)
    · exact slow

end Mathri.Atan.Cell
