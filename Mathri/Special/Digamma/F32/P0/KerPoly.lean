/-
The polynomials of the fast binary32 `digamma` (`Mathri.Special.Digamma.F32.P0.Ker`) in every rounding mode, their rounding errors
bounded by computation (`Mathri.IR.SL.absRunM`): `lOps`, `aOps`, `qOps` on an argument near its ideal (`lOps_spec`, `aOps_spec`, `qOps_spec`).
-/
module

public import Mathri.Special.Digamma.F32.P0.Ker
import Mathri.IR.SL.Sound
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

private def cfg1 : SL.Cfg := ⟨2 ^ 256, 0⟩

private theorem cfg1_ok : cfg1.Ok 1 :=
  ⟨zero_le_one, le_rfl, by rw [SL.S_eq]; unfold cfg1; push_cast; norm_num, .inr (by simp [cfg1])⟩

/-- The bounds of an argument below `2^-b`, within `2^-e` of its ideal. -/
private def av (b e : ℕ) : SL.AV := ⟨2 ^ (256 - b), 0, 2 ^ (256 - e), 0, 1074⟩

private theorem av_good {b e : ℕ} (hb : b ≤ 256) (he : e ≤ 256) {x : Binary64} {X : ℝ} (f : Fin64 x)
    (h1 : |X| ≤ 1 / 2 ^ b) (h2 : |val x - X| ≤ 1 / 2 ^ e) : (av b e).Good 1 x X := by
  have k : ∀ {n : ℕ}, n ≤ 256 → (1 : ℝ) / 2 ^ n * 2 ^ 256 = 2 ^ (256 - n) := by
    intro n hn
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hn]
  refine ⟨f, ?_, by simp [av, mul_nonneg (abs_nonneg _) SL.S_pos.le], ?_, fun h => absurd h (lt_irrefl _)⟩
  · rw [SL.S_eq, one_pow, mul_one]; unfold av; push_cast
    rw [← k hb]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [SL.S_eq, one_pow, mul_one]; unfold av; push_cast
    rw [← k he]; exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The check: the error of the last value is at most `2^-t`. -/
private def runOK (ops : List SL.Op) (b e t : ℕ) : Bool :=
  match SL.absRunM cfg1 ops [av b e] with
  | some (r :: _) => decide (r.p = 0 ∧ r.e ≤ 2 ^ (256 - t) ∧ t ≤ 256)
  | _ => false

private theorem runOK_spec (m : Mode) {ops : List SL.Op} {b e t : ℕ} (h : runOK ops b e t = true) (hb : b ≤ 256) (he : e ≤ 256)
    {x : Binary64} {X : ℝ} (f : Fin64 x) (h1 : |X| ≤ 1 / 2 ^ b) (h2 : |val x - X| ≤ 1 / 2 ^ e) :
    Fin64 ((SL.runM m ops [x]).getD 0 (SL.word 0)) ∧
      |val ((SL.runM m ops [x]).getD 0 (SL.word 0)) - (SL.irunM m ops [x] [X]).getD 0 0| ≤ 1 / 2 ^ t := by
  unfold runOK at h
  split at h
  swap; · exact absurd h Bool.false_ne_true
  rename_i r rs hr
  obtain ⟨hp, hE, ht⟩ := of_decide_eq_true h
  have G : SL.Goods 1 [av b e] [x] [X] := ⟨av_good hb he f h1 h2, trivial⟩
  have g := SL.goods_get (SL.absRunM_good m cfg1_ok ops G hr) (i := 0) rfl
  refine ⟨g.1, ?_⟩
  have k := g.2.e
  rw [hp, pow_zero, mul_one, SL.S_eq] at k
  have hE' : (r.e : ℝ) ≤ 2 ^ (256 - t) := by exact_mod_cast hE
  rw [le_div_iff₀ (by positivity)]
  have e1 : (2 : ℝ) ^ 256 = 2 ^ (256 - t) * 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  have h3 := k.trans hE'
  rw [e1] at h3
  have p : (0 : ℝ) < 2 ^ (256 - t) := by positivity
  refine le_of_mul_le_mul_right ?_ p
  linarith only [h3]

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : val (SL.word w) = q := (of_decodes h).2

/-! ## `log(1 + r)` -/

/-- The polynomial of `lOps`. -/
noncomputable def lP (r : ℝ) : ℝ :=
  r + r * r * (-1 / 2 + r * (6004799503160661 / 2 ^ 54) + r * r * (-1 / 4 + r * (3602879701896397 / 2 ^ 54)))

private theorem l_ideal (m : Mode) (r : Binary64) (R : ℝ) :
    (SL.irunM m lOps [r] [R]).getD 0 0 = R + R * R * (val (SL.word 0xbfe0000000000000) + R * val (SL.word 0x3fd5555555555555) +
      R * R * (val (SL.word 0xbfd0000000000000) + R * val (SL.word 0x3fc999999999999a))) := rfl

theorem lOps_spec (m : Mode) {r : Binary64} {R : ℝ} (f : Fin64 r) (h1 : |R| ≤ 1 / 2 ^ 7) (h2 : |val r - R| ≤ 1 / 2 ^ 50) :
    Fin64 ((SL.runM m lOps [r]).getD 0 (SL.word 0)) ∧
      |val ((SL.runM m lOps [r]).getD 0 (SL.word 0)) - lP R| ≤ 1 / 2 ^ 49 := by
  have h := runOK_spec m (ops := lOps) (b := 7) (e := 50) (t := 49) (by decide +kernel) (by norm_num) (by norm_num) f h1 h2
  rw [l_ideal, wv_of (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel),
    wv_of (w := 0x3fd5555555555555) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel),
    wv_of (w := 0xbfd0000000000000) (q := -1 / 4) (by decide +kernel),
    wv_of (w := 0x3fc999999999999a) (q := 3602879701896397 / 2 ^ 54) (by decide +kernel)] at h
  push_cast at h
  exact h

/-! ## `A(v)` -/

/-- The polynomial of `aOps`. -/
noncomputable def aP (v : ℝ) : ℝ :=
  v * (1 / 2) + v * v * (6004799503160661 / 2 ^ 56 - v * v * (4803839602528529 / 2 ^ 59 -
    v * v * (285942833483841 / 2 ^ 56 - v * v * (4803839602528529 / 2 ^ 60))))

private theorem a_ideal (m : Mode) (v : Binary64) (V : ℝ) :
    (SL.irunM m aOps [v] [V]).getD 0 0 = V * val (SL.word 0x3fe0000000000000) + V * V * (val (SL.word 0x3fb5555555555555) -
      V * V * (val (SL.word 0x3f81111111111111) - V * V * (val (SL.word 0x3f70410410410410) -
        V * V * val (SL.word 0x3f71111111111111)))) := rfl

theorem aOps_spec (m : Mode) {v : Binary64} {V : ℝ} (f : Fin64 v) (h1 : |V| ≤ 1 / 2 ^ 3) (h2 : |val v - V| ≤ 1 / 2 ^ 53) :
    Fin64 ((SL.runM m aOps [v]).getD 0 (SL.word 0)) ∧
      |val ((SL.runM m aOps [v]).getD 0 (SL.word 0)) - aP V| ≤ 1 / 2 ^ 50 := by
  have h := runOK_spec m (ops := aOps) (b := 3) (e := 53) (t := 50) (by decide +kernel) (by norm_num) (by norm_num) f h1 h2
  rw [a_ideal, wv_of (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel),
    wv_of (w := 0x3fb5555555555555) (q := 6004799503160661 / 2 ^ 56) (by decide +kernel),
    wv_of (w := 0x3f81111111111111) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel),
    wv_of (w := 0x3f70410410410410) (q := 285942833483841 / 2 ^ 56) (by decide +kernel),
    wv_of (w := 0x3f71111111111111) (q := 4803839602528529 / 2 ^ 60) (by decide +kernel)] at h
  push_cast at h
  exact h

/-! ## `Q(w)` -/

/-- The polynomial of `qOps`. -/
noncomputable def qP (w : ℝ) : ℝ :=
  2904524823136211 / 2 ^ 51 + w * (5932014154646659 / 2 ^ 55) + w * w * (1249699319850057 / 2 ^ 55 + w * (4700871642552041 / 2 ^ 59)) +
    w * w * (w * w) * (573333526404287 / 2 ^ 58 + w * (2269747834427425 / 2 ^ 62) +
      w * w * (2259657344839851 / 2 ^ 64 + w * (4510526850871055 / 2 ^ 67)) + w * w * (w * w) * (1126666110619955 / 2 ^ 67))

private theorem q_ideal (m : Mode) (w : Binary64) (W : ℝ) :
    (SL.irunM m qOps [w] [W]).getD 0 0 = val (SL.word 0x3ff4a34cc4a60fa6) + W * val (SL.word 0x3fc51322ac7d8483) +
      W * W * (val (SL.word 0x3fa1c26130249124) + W * val (SL.word 0x3f80b36af86396e9)) +
      W * W * (W * W) * (val (SL.word 0x3f604b8ce96ee5f8) + W * val (SL.word 0x3f4020a5b2cd3042) +
        W * W * (val (SL.word 0x3f200e4af2b4e156) + W * val (SL.word 0x3f00064cdeb22f0f)) +
          W * W * (W * W) * val (SL.word 0x3ee002c9953744cc)) := rfl

theorem qOps_spec (m : Mode) {w : Binary64} {W : ℝ} (f : Fin64 w) (h1 : |W| ≤ 1 / 2 ^ 1) (h2 : |val w - W| ≤ 1 / 2 ^ 53) :
    Fin64 (qM m w) ∧ |val (qM m w) - qP W| ≤ 1 / 2 ^ 49 := by
  have h := runOK_spec m (ops := qOps) (b := 1) (e := 53) (t := 49) (by decide +kernel) (by norm_num) (by norm_num) f h1 h2
  rw [q_ideal, wv_of (w := 0x3ff4a34cc4a60fa6) (q := 2904524823136211 / 2 ^ 51) (by decide +kernel),
    wv_of (w := 0x3fc51322ac7d8483) (q := 5932014154646659 / 2 ^ 55) (by decide +kernel),
    wv_of (w := 0x3fa1c26130249124) (q := 1249699319850057 / 2 ^ 55) (by decide +kernel),
    wv_of (w := 0x3f80b36af86396e9) (q := 4700871642552041 / 2 ^ 59) (by decide +kernel),
    wv_of (w := 0x3f604b8ce96ee5f8) (q := 573333526404287 / 2 ^ 58) (by decide +kernel),
    wv_of (w := 0x3f4020a5b2cd3042) (q := 2269747834427425 / 2 ^ 62) (by decide +kernel),
    wv_of (w := 0x3f200e4af2b4e156) (q := 2259657344839851 / 2 ^ 64) (by decide +kernel),
    wv_of (w := 0x3f00064cdeb22f0f) (q := 4510526850871055 / 2 ^ 67) (by decide +kernel),
    wv_of (w := 0x3ee002c9953744cc) (q := 1126666110619955 / 2 ^ 67) (by decide +kernel)] at h
  push_cast at h
  exact h

end Mathri.Special.Digamma.F32.Fast
