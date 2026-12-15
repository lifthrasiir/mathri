/-
The CellPoly `tanf` (docs/cellpoly.md, docs/tanf.md) rounds `tan x` in every mode
(`tcpF_isRound`), from the table-maker's-dilemma axiom in the form `TcpCell` and the checks of
`TcpOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `2^-47·|tan x|` of `tan x` (`tcpKer_spec`), so in the cell of `tan x`, with its sign;
* at a listed input that is no exception, the kernel's `y` at `x` and at `-x` lies strictly inside
  the listed cell in each mode (`tcpNearOK`, by evaluation);
* the exceptions are keyed by the word of `|x|`: their binary64 `z` lies strictly inside the listed
  cell, with the sign of `tan |x|`, which the kernel gives in `.nearest` (`tcpExcOK`); the program
  returns `rnd(±z)` with the sign of `x`;
* below `2^-12`, `x·(1 + 2^-28)` lies in the cell just above `|x|`, as does `tan x`.
-/
module

public import Mathri.Tan.F32.CR.CellPoly.Main
public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
public import Mathri.Tan.Spec
public import Mathri.Sin.F32.CR.CellPoly.Spec
import Mathri.Sin.F32.CR.CellPoly.Tiny
import Mathri.F32.CellReal
import Mathri.Tan.F64.Fn
import Mathri.F32.Grid
import Mathri.F32.Ends
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Ops
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.Mode
import Mathri.F64.ModeRound
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)

set_option exponentiation.threshold 2000

/-! ## The axiom's form -/

/-- The table-maker's dilemma for `tan` on the 25-bit grid, from `2^-12`: the form of
`Mathri.TMD.tanf_cell`. -/
def TcpCell (near : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 12 ≤ F32.val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => F32.g25 n < |Real.tan (F32.val x)| ∧ |Real.tan (F32.val x)| < F32.g25 (n + 1)
    | none => ∃ n : ℕ,
        F32.g25 n < |Real.tan (F32.val x)| - 1 / 2 ^ 47 * |Real.tan (F32.val x)| ∧
        |Real.tan (F32.val x)| + 1 / 2 ^ 47 * |Real.tan (F32.val x)| < F32.g25 (n + 1)

/-! ## The checks -/

/-- Every exception `(w, z)`: the word of a positive binary32, listed with a cell `n` that holds
`|z|` strictly, `z` with the sign of the kernel's result at `w` (in `.nearest`), which is that of
`tan`. -/
noncomputable def tcpExcOK (W : TcpWords) (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 31) && decide (p.2 < 2 ^ 64) &&
    match near.lookup p.1, ExecFloat.Binary.toRat? (f64w p.2),
        ExecFloat.Binary.toRat? (tcpKerM .nearest W (ExecFloat.Binary.ofNatBits p.1)) with
    | some n, some q, some r =>
      decide (q ≠ 0) && decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) &&
        decide (|q| ≤ 16777215 * 2 ^ 104) && decide (q < 0 ↔ r < 0)
    | _, _, _ => false

/-- At every listed `|x|` (word `w`, cell `n`) that is no exception, the kernel's result in the
mode `m` at `x` and at `-x` lies strictly inside the cell `n`. -/
noncomputable def tcpNearOK (m : Mode) (W : TcpWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => scpHasExc E p.1 ||
    (scpCellO p.2 (tcpKerM m W (ExecFloat.Binary.ofNatBits p.1)) &&
      scpCellO p.2 (tcpKerM m W (-(ExecFloat.Binary.ofNatBits p.1 : Binary32))))

theorem tcpNearOK_append {m : Mode} {W : TcpWords} {E a b : List (ℕ × ℕ)}
    (ha : tcpNearOK m W E a = true) (hb : tcpNearOK m W E b = true) :
    tcpNearOK m W E (a ++ b) = true := by
  unfold tcpNearOK at *
  rw [List.all_append, ha, hb]
  rfl

/-- The checks of one instance of the CellPoly `tanf`, beside the axiom. -/
structure TcpOK (W : TcpWords) (E : List (ℕ × ℕ)) (H : ExHash) (near : List (ℕ × ℕ))
    (cq pc : List ℚ) (a : TcpAcc) (b : ℚ) (rest : List ℚ) : Prop where
  ker : TcpKerOK W cq pc a b rest
  hash : cpHashOK H E = true
  excOK : tcpExcOK W E near = true
  nearOK : ∀ m : Mode, tcpNearOK m W E near = true

/-! ## Lemmas -/

private theorem maxQ : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; push_cast
  rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]

private theorem maxR_ge : (2 ^ 32 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

theorem cpLook_some {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, a = BitVec.ofNat 32 p.1 ∧ z = p.2 := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    simp only [cpLook] at h
    split_ifs at h with hp
    · exact ⟨p, List.mem_cons_self, hp, (Option.some.inj h).symm⟩
    · obtain ⟨q, hq, h1, h2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem cpLook_none {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, a ≠ BitVec.ofNat 32 p.1 := by
  induction E with
  | nil => simp
  | cons p l ih =>
    simp only [cpLook] at h
    split_ifs at h with hp
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact ih h q hq

/-- `|tan |v|| = |tan v|`. -/
theorem tan_abs_abs (v : ℝ) : |Real.tan (|v|)| = |Real.tan v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.tan_neg, abs_neg]

/-- The kernel's error gives the sign of `f`, and puts `|y|` within `2^-47·|f|` of `|f|`. -/
private theorem tcp_sign_of_err {y f : ℝ}
    (he : |y - f| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |f| + 2 * η) (hf : 1 / 2 ^ 32 ≤ |f|) :
    (y < 0 ↔ f < 0) ∧ y ≠ 0 ∧ |f| - 1 / 2 ^ 47 * |f| < |y| ∧ |y| < |f| + 1 / 2 ^ 47 * |f| := by
  have hη : 2 * η < 1 / 2 ^ 60 * |f| := by
    have : (2 : ℝ) * η = 2 * 2 ^ (-1075 : ℤ) := rfl
    rw [this, zpow_neg, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ (1075 : ℕ) by norm_num]
    have h2 : 1 / 2 ^ 60 * (1 / 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 60 * |f| :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    exact lt_of_lt_of_le (by norm_num) h2
  have hb : |y - f| < 1 / 2 ^ 47 * |f| := by linarith only [he, hη]
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) hf
  rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
  · rw [abs_of_neg hn] at hb b1 b2 hf0 ⊢
    have : y < 0 := by linarith only [b2, hn, hf0]
    refine ⟨⟨fun _ => hn, fun _ => this⟩, this.ne, ?_, ?_⟩
    · rw [abs_of_neg this]; linarith only [b2]
    · rw [abs_of_neg this]; linarith only [b1]
  · rw [abs_of_pos hp] at hb b1 b2 hf0 ⊢
    have : 0 < y := by linarith only [b1, hp, hf0]
    refine ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩,
      this.ne', ?_, ?_⟩
    · rw [abs_of_pos this]; linarith only [b1]
    · rw [abs_of_pos this]; linarith only [b2]

/-- The sign bit of `x`: `1` exactly for a negative `x`. -/
private theorem tcp_sgn {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32 ↔ F32.val x < 0) := by
  obtain ⟨hs01, hs0⟩ := scpSgn_spec false hx h0
  simp only [scpSgn, Bool.false_eq_true, ite_false, false_or] at hs01 hs0
  rcases hs01 with h | h
  · rw [h]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd (hs0.1 h) (not_lt.2 h'.le)⟩
  · rw [h]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact hn
    · exact absurd (hs0.2 hp) (by rw [h]; decide)

/-! ## The kernel's branch -/

/-- **The kernel's branch**: a finite `x` with `|x| ≥ 2^-12`. -/
theorem tcp_main {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hs : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (Real.tan (F32.val x))
      (tcpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (tcpKerM m W x))) := by
  have hw := F32.bits32_lt x
  have hlo : (1 : ℝ) / 4096 ≤ |F32.val x| := by
    have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
    have hw' : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rw [hw'] at hc
    rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge
  have h0 : F32.val x ≠ 0 := fun h' => by rw [h', abs_zero] at hlo; norm_num at hlo
  -- the axiom at `|x|`
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hA
  have hxa := F32.abs_fin hx
  have hva := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = A := by
    rw [F32.toNatBits_abs, F32.ax_toNat]
  have hF := hax _ hxa (by rw [hva]; linarith only [hlo])
  rw [hwa, hva, tan_abs_abs] at hF
  have hax' : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 A := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  rw [hax']
  obtain ⟨yf, yerr, yflo, yfhi⟩ := tcpKer_spec h.ker m hx hlo
  unfold tcpExc
  generalize hlk : cpLook E (BitVec.ofNat 32 A) = o
  cases o with
  | none =>
    have hne := cpLook_none hlk
    obtain ⟨hsg, hy0, hy1, hy2⟩ := tcp_sign_of_err yerr yflo
    generalize hl : near.lookup A = ol at hF
    cases ol with
    | some n =>
      obtain ⟨f1, f2⟩ := hF
      have hmem := mem_of_lookup hl
      have hck := List.all_eq_true.1 (h.nearOK m) _ hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hck
      have hnx : scpHasExc E A = false := by
        unfold scpHasExc
        rw [List.any_eq_false]
        intro q hq he
        rw [beq_iff_eq] at he
        exact hne q hq (by rw [he])
      rcases hck with h1 | ⟨h1, h2⟩
      · exact absurd h1 (by rw [hnx]; decide)
      have hc : scpCellO n (tcpKerM m W x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hp | hp
        · have hAx : A = ExecFloat.Binary.toNatBits x := by rw [hA]; exact Nat.mod_eq_of_lt hp
          rw [hAx, ExecFloat.Binary.ofNatBits_toNatBits] at h1; exact h1
        · have hA31 : A < 2 ^ 31 := by rw [hA]; omega
          have hAx : A + 2 ^ 31 = ExecFloat.Binary.toNatBits x := by rw [hA]; omega
          have hneg : -(ExecFloat.Binary.ofNatBits A : Binary32) = x := by
            rw [← F32.ofNatBits_xor_sign, F32.toNatBits_ofNatBits32 A (by omega),
              F32.toNat_xor_sign hA31, hAx, ExecFloat.Binary.ofNatBits_toNatBits]
          rw [hneg] at h2; exact h2
      obtain ⟨-, c1, c2, c3⟩ := scpCellO_spec hc
      exact F32.isRound_of_cell_signed m n yf hy0 hsg c3 c1 c2 f1 f2
    | none =>
    obtain ⟨n, f1, f2⟩ := hF
    refine F32.isRound_of_cell_signed m n yf hy0 hsg ?_ (by linarith only [f1, hy1])
      (by linarith only [f2, hy2]) ?_ ?_
    · have : 1 / 2 ^ 47 * |Real.tan (F32.val x)| ≤ 1 / 2 ^ 47 * 2 ^ 31 :=
        mul_le_mul_of_nonneg_left yfhi (by norm_num)
      have h2 := maxR_ge
      have h3 : (2 : ℝ) ^ 31 + 1 / 2 ^ 47 * 2 ^ 31 ≤ 2 ^ 32 := by norm_num
      linarith only [this, h2, h3, hy2, yfhi]
    · have : 0 ≤ 1 / 2 ^ 47 * |Real.tan (F32.val x)| := by positivity
      linarith only [f1, this]
    · have : 0 ≤ 1 / 2 ^ 47 * |Real.tan (F32.val x)| := by positivity
      linarith only [f2, this]
  | some z =>
    obtain ⟨p, hp, hpe, hz⟩ := cpLook_some hlk
    have hck := List.all_eq_true.1 h.excOK p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨hp31, hp64⟩, hck⟩ := hck
    have hAp : A = p.1 := by
      have := congrArg BitVec.toNat hpe
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    dsimp only
    rw [hz, Nat.mod_eq_of_lt hp64]
    rw [← hAp, ← hwa, ExecFloat.Binary.ofNatBits_toNatBits, hwa] at hck
    generalize hlk' : near.lookup A = o at hF hck
    generalize hzq : ExecFloat.Binary.toRat? (f64w p.2) = oz at hck
    generalize hr : ExecFloat.Binary.toRat? (tcpKerM .nearest W (ExecFloat.Binary.abs x)) = orr
      at hck
    cases o with
    | none => exact absurd hck (by simp)
    | some n =>
    cases oz with
    | none => exact absurd hck (by simp)
    | some q =>
    cases orr with
    | none => exact absurd hck (by simp)
    | some r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩ := hck
    obtain ⟨f1, f2⟩ := hF
    have zf : Fin64 (f64w p.2) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hzq
    have zv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hzq
    have rv : val (tcpKerM .nearest W (ExecFloat.Binary.abs x)) = r :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hr
    -- the sign of `tan |x|` from the kernel at `|x|`
    obtain ⟨-, aerr, aflo, -⟩ := tcpKer_spec h.ker .nearest hxa (by rw [hva, abs_abs]; exact hlo)
    obtain ⟨asg, -, -, -⟩ := tcp_sign_of_err aerr aflo
    rw [rv, hva] at asg
    have hq : (q : ℝ) < 0 ↔ Real.tan |F32.val x| < 0 := by
      rw [← asg]; exact_mod_cast q4
    have hT0 : Real.tan |F32.val x| ≠ 0 := by
      intro h'; rw [hva, h', abs_zero] at aflo; norm_num at aflo
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast q0
    have habs : |(q : ℝ)| = ((|q| : ℚ) : ℝ) := by rw [Rat.cast_abs]
    have hsx := tcp_sgn hx h0
    -- the signed result
    obtain ⟨af, av⟩ : Fin64 (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
          then -f64w p.2 else f64w p.2) ∧
        val (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
          then -f64w p.2 else f64w p.2) = (if F32.val x < 0 then -(q : ℝ) else q) := by
      by_cases hn : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
      · rw [ite_eq_left hn, ite_eq_left (hsx.1 hn)]; exact ⟨neg_fin zf, by rw [val_neg zf, zv]⟩
      · rw [ite_eq_right hn, ite_eq_right (fun h' => hn (hsx.2 h'))]; exact ⟨zf, zv⟩
    have hav : |val (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32
        then -f64w p.2 else f64w p.2)| = ((|q| : ℚ) : ℝ) := by
      rw [av, ← habs]; split_ifs <;> simp
    refine F32.isRound_of_cell_signed m n af ?_ ?_ ?_ ?_ ?_ f1 f2
    · rw [av]; split_ifs <;> simp [hq0]
    · rw [av]
      rcases lt_or_gt_of_ne h0 with hn | hp'
      · rw [ite_eq_left hn, show F32.val x = -|F32.val x| by rw [abs_of_neg hn]; ring, Real.tan_neg]
        constructor
        · intro h'; have : 0 < (q : ℝ) := by linarith only [h']
          have : 0 < Real.tan |F32.val x| := by
            rcases lt_or_gt_of_ne hT0 with h'' | h''
            · exact absurd (hq.2 h'') (not_lt.2 this.le)
            · exact h''
          linarith only [this]
        · intro h'; have : 0 < Real.tan |F32.val x| := by linarith only [h']
          have : 0 < (q : ℝ) := by
            rcases lt_or_gt_of_ne hq0 with h'' | h''
            · exact absurd (hq.1 h'') (not_lt.2 this.le)
            · exact h''
          linarith only [this]
      · rw [ite_eq_right (not_lt.2 hp'.le), show F32.val x = |F32.val x| from (abs_of_pos hp').symm]
        exact hq
    · rw [hav, ← maxQ]; exact_mod_cast q3
    · rw [hav, ← g25Q_eq]; exact_mod_cast q1
    · rw [hav, ← g25Q_eq]; exact_mod_cast q2

/-! ## The tiny inputs -/

/-- The cell of the 25-bit grid just above a nonzero binary32 `|x|`. -/
theorem tcp_cell_up {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n = |F32.val x| ∧ |F32.val x| * (1 + 1 / 2 ^ 25) ≤ F32.g25 (n + 1) := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := scp_scale hx h0
  have hk := two_zpow_pos K
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hNK
  refine ⟨F32.cellIdx K N, by rw [g1, hx'], ?_⟩
  rw [g2, hx']
  have : (N : ℝ) < 2 ^ 25 := by exact_mod_cast hN
  have h2 : (N : ℝ) * (1 / 2 ^ 25) ≤ 1 := by
    rw [mul_one_div, div_le_one (by norm_num)]; exact this.le
  have e : (N : ℝ) * 2 ^ K * (1 + 1 / 2 ^ 25) = (N + N * (1 / 2 ^ 25)) * 2 ^ K := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith only [h2]) hk.le

theorem tcpWTiny : Fin64 (f64w wtcpTiny) ∧ val (f64w wtcpTiny) = 1 + 1 / 2 ^ 28 := by
  have := of_decodes (w := wtcpTiny) (q := 1 + 1 / 2 ^ 28) (by decide +kernel); simpa using this

/-- `x·(1 + 2^-28)` is exact. -/
private theorem tcp_mul_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hsmall : |F32.val x| < 1) :
    Fin64 (ExecFloat.Binary.mul (extM m x) (f64w wtcpTiny) m) ∧
      val (ExecFloat.Binary.mul (extM m x) (f64w wtcpTiny) m) = F32.val x * (1 + 1 / 2 ^ 28) := by
  obtain ⟨hc, hcv⟩ := tcpWTiny
  obtain ⟨hef, hev⟩ := extM_spec m hx
  rw [← hev, ← hcv]
  refine mulM_exact m hef hc ?_ ?_
  · rw [hev, hcv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 28)]
    have : |F32.val x| * (1 + 1 / 2 ^ 28) ≤ 2 :=
      (mul_le_mul hsmall.le (by norm_num : (1 + 1 / 2 ^ 28 : ℝ) ≤ 2) (by norm_num)
        (by norm_num)).trans (by norm_num)
    exact this.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num)
  · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * (2 ^ 28 + 1), e - 28, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_sub₀ (by norm_num)]; ring
    · rw [abs_mul]
      calc |M| * |(2 ^ 28 + 1 : ℤ)| ≤ (2 ^ 24 - 1) * (2 ^ 28 + 1) :=
            mul_le_mul (by omega) (by norm_num) (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

/-- `a < tan a < a(1 + 2^-25)` for `0 < a < 2^-12`. -/
theorem tcp_tan_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 12) :
    a < Real.tan a ∧ Real.tan a < a * (1 + 1 / 2 ^ 25) := by
  have hpi := Real.pi_gt_three
  refine ⟨Real.lt_tan h0 (by linarith only [h1, hpi]), ?_⟩
  obtain ⟨ht, -⟩ := tan_sub_le (x := a) (by rw [abs_of_pos h0]; exact h1.le)
  rw [abs_of_pos h0] at ht
  have ha2 : a ^ 2 < 1 / 2 ^ 24 := by
    have := mul_lt_mul'' h1 h1 h0.le h0.le; nlinarith only [this]
  have e : a ^ 3 = a * a ^ 2 := by ring
  have h3 : a ^ 3 < a * (1 / 2 ^ 24) := by rw [e]; exact mul_lt_mul_of_pos_left ha2 h0
  have h4 : 7 / 20 * (a * (1 / 2 ^ 24)) < a * (1 / 2 ^ 25) := by nlinarith only [h0]
  have := (abs_le.1 ht).2
  linarith only [this, h3, h4]

/-- **tanf**, `0 < |x| < 2^-12`. -/
theorem tcpTiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.tan (F32.val x))
      (rndM m (ExecFloat.Binary.mul (extM m x) (f64w wtcpTiny) m)) := by
  obtain ⟨yf, yv⟩ := tcp_mul_exact m hx (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := tcp_cell_up hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := tcp_tan_tiny ha h1
  have hT : |Real.tan (F32.val x)| = Real.tan |F32.val x| := by
    rw [← tan_abs_abs]; exact abs_of_pos (by linarith only [s1, ha])
  have hy : |val (ExecFloat.Binary.mul (extM m x) (f64w wtcpTiny) m)| =
      |F32.val x| * (1 + 1 / 2 ^ 28) := by
    rw [yv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 28)]
  have hsg : Real.tan (F32.val x) < 0 ↔ F32.val x < 0 := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h] at s1 ha
      exact ⟨fun h' => absurd h' (not_lt.2 (by linarith only [s1, ha])),
        fun h' => absurd h' (not_lt.2 h)⟩
    · rw [abs_of_neg h, Real.tan_neg] at s1
      exact ⟨fun _ => h, fun _ => by linarith only [s1, h]⟩
  refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv]; exact mul_ne_zero h0 (by norm_num)
  · rw [yv, hsg]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 ≤ F32.val x * (1 + 1 / 2 ^ 28) := mul_nonneg hc (by norm_num)
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h (by norm_num)
  · rw [hy]
    have : |F32.val x| * (1 + 1 / 2 ^ 28) ≤ 1 :=
      (mul_le_mul h1.le (show (1 + 1 / 2 ^ 28 : ℝ) ≤ 2 by norm_num) (by norm_num)
        (by norm_num)).trans (by norm_num)
    exact this.trans (le_trans (by norm_num) maxR_ge)
  · rw [hy, g1]; nlinarith only [ha]
  · rw [hy]
    have : |F32.val x| * (1 + 1 / 2 ^ 28) < |F32.val x| * (1 + 1 / 2 ^ 25) :=
      mul_lt_mul_of_pos_left (by norm_num) ha
    linarith only [this, g2]
  · rw [hT, g1]; exact s1
  · rw [hT]; linarith only [s2, g2]

/-! ## The whole function -/

/-- **Every finite nonzero input**: the program's result in the mode `m` is the rounding of
`tan x` in `m`. -/
theorem tcpF_isRound {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (Real.tan (F32.val x)) (tcpF m W E x) := by
  have hax' := F32.ax_toNat x
  have hfin := F32.fin_ax hx
  rw [hax', show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  unfold tcpF
  dsimp only
  rw [hax', show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_left hfin]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left hs]
    have h1 : |F32.val x| < 1 / 2 ^ 12 := by
      have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
      have hw : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
      rw [hw] at hc
      exact hc.1 hs
    have hz : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = 0#32 := by
      intro hz
      have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by rw [← hax', hz]; rfl
      exact h0 ((F32.val_word_sign x hx).2.2.2 hz')
    rw [ite_eq_right hz]
    exact tcpTiny m hx h0 h1
  · rw [ite_eq_right hs]
    exact tcp_main h hax m hx hs

/-- Every input that is not finite gives a NaN. -/
theorem tcpF_nan (m : Mode) (W : TcpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (tcpF m W E x) = true := by
  have hw := F32.bits32_lt x
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra hc; exact hx ((F32.fin_iff_word x).2 hc)
  unfold tcpF
  dsimp only
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega)]
  decide

/-- The signed zeros are returned as they are. -/
theorem tcpF_zero (m : Mode) (W : TcpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : tcpF m W E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hz' : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; rw [F32.ax_toNat, hz]; rfl
  unfold tcpF
  dsimp only
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl, hz]
  simp only [hz']
  rfl

/-! ## The promises in every mode -/

/-- What the CellPoly `tanf` promises in the mode `m`: the rounding of `tan x` in `m` on every
finite `x ≠ 0`, NaN on NaN and the infinities, and the signed zeros as they are. -/
def TanSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (Real.tan (F32.val x)) (f x)) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

theorem tcpF_tan {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode) :
    TanSpec32RM m (tcpF m W E) :=
  ⟨fun _ hx h0 => tcpF_isRound h hax m hx h0, fun _ hx => tcpF_nan m W E hx,
    fun _ hx h0 => tcpF_zero m W E hx h0⟩

/-! ## Round-to-nearest -/

private theorem gM (m : Mode) : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  exact Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) m

private theorem gmM (m : Mode) : Model.roundAt F32.fmt (-F32.maxR) m = -F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  exact Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨-16777215, 104, by norm_num, by norm_num, by norm_num⟩) m

/-- `|tan x| > 2^-150` at a nonzero binary32 `x`. -/
theorem tcp_tan_gt {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ}
    (h : TcpOK W E H near cq pc a b rest) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) : 2 ^ (-150 : ℤ) < |Real.tan (F32.val x)| ∧
      |Real.tan (F32.val x)| ≤ F32.maxR := by
  rw [show (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 by norm_num]
  have hM := maxR_ge
  by_cases hlo : 1 / 4096 ≤ |F32.val x|
  · obtain ⟨-, -, yflo, yfhi⟩ := tcpKer_spec h.ker .nearest hx hlo
    exact ⟨lt_of_lt_of_le (by norm_num) yflo, yfhi.trans (le_trans (by norm_num) hM)⟩
  · push Not at hlo
    have hlo' : |F32.val x| < 1 / 2 ^ 12 := by norm_num at hlo ⊢; exact hlo
    have hpos : 0 < |F32.val x| := abs_pos.2 h0
    obtain ⟨t1, t2⟩ := tcp_tan_tiny hpos hlo'
    have hg := scp_abs_ge hx h0
    norm_num at hg
    rw [← tan_abs_abs, abs_of_pos (by linarith only [t1, hpos])]
    refine ⟨by linarith only [t1, hg], ?_⟩
    have : |F32.val x| * (1 + 1 / 2 ^ 25) ≤ 1 := by nlinarith only [hlo']
    linarith only [t2, this, hM]

/-- **Round-to-nearest from the promise `.cr`**: the current `mathri_tanf_cr` keeps
`TanSpec32RM .nearest`. -/
theorem tanSpecRM_of_CR {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ} (h : TcpOK W E H near cq pc a b rest)
    {f : Binary32 → Binary32} (hf : TanSpecCR f) : TanSpec32RM .nearest f := by
  refine ⟨fun x hx h0 => ?_, hf.2.1, hf.2.2⟩
  obtain ⟨hg, hv⟩ := tcp_tan_gt h hx h0
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have u := gM .nearest ▸ Model.roundAt_mono F32.fmt h2 .nearest
  have l := gmM .nearest ▸ Model.roundAt_mono F32.fmt h1 .nearest
  unfold F32.IsRound
  rw [ite_eq_left (abs_le.2 ⟨l, u⟩)]
  exact ⟨(hf.1 x hx).1, (hf.1 x hx).2, fun h' => absurd h' (F32.rn_ne_zero hg)⟩

/-- **Round-to-nearest**: the promise `.cr` of `tanf` (`TanSpecCR`). -/
theorem tanSpecCR_of_RM {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq pc : List ℚ} {a : TcpAcc} {b : ℚ} {rest : List ℚ} (h : TcpOK W E H near cq pc a b rest)
    {f : Binary32 → Binary32} (hf : TanSpec32RM .nearest f) : TanSpecCR f := by
  refine ⟨fun x hx => ?_, hf.2.1, hf.2.2⟩
  by_cases h0 : F32.val x = 0
  · rw [hf.2.2 x hx h0, h0, Real.tan_zero]
    refine ⟨hx, ?_⟩
    exact (Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _).symm
  · have hr := hf.1 x hx h0
    obtain ⟨-, hv⟩ := tcp_tan_gt h hx h0
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    have u := gM .nearest ▸ Model.roundAt_mono F32.fmt h2 .nearest
    have l := gmM .nearest ▸ Model.roundAt_mono F32.fmt h1 .nearest
    unfold F32.IsRound at hr
    rw [ite_eq_left (abs_le.2 ⟨l, u⟩)] at hr
    exact ⟨hr.1, hr.2.1⟩

end Mathri.Tan
