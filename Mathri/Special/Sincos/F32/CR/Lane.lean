/-
`sinf` and `cosf` at once in the directed modes, on every input, with one reduction and one kernel: the row kernel of
`mathri_sinf_cr` (`Mathri.Sin.F32.AnyMode.RowDir`) on the reduction of `2^-12 ≤ |x| < 2^20` or, from `2^20` up, on the
Payne–Hanek one (`Mathri.Special.Sincos.F32.CR.RowPH`). Only the reductions are apart, so lanes of both kinds share the kernel.

The value before the last rounding is within `(2^-48 - 2^-60)·|f|` of the function `f` (`farK_err`), inside the axioms
`sinf_cell` and `cosf_cell`; at each of their listed inputs it is evaluated (`farNearOK`, and `dirNearOK` below `2^20`).
-/
module

public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Special.Sincos.F32.CR.RowPH
public import Mathri.Special.Sincos.F32.CR.Full
import Mathri.F32.Hard
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Sin.Row FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The value -/

/-- The reduction from `2^20` up: that of `|x|`, negated for `x < 0`. -/
def farRed (m : Mode) (W : ScpWords) (x : Binary32) : Binary64 × BitVec 32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let p := rowPHM m W.T0 W.T1 W.T2 W.T3 ux
  if ux.toNat < (0x80000000#32).toNat then p else (-p.1, 0#32 - p.2)

/-- The value before the last rounding, from `2^20` up. -/
def farK (m : Mode) (c : Bool) (W : ScpWords) (x : Binary32) : Binary64 :=
  ksinM m (kerI c (farRed m W x).2) (farRed m W x).1

/-- The value before the last rounding. -/
def lnK (m : Mode) (c : Bool) (W : ScpWords) (x : Binary32) : Binary64 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat then kerD m c x
  else farK m c W x

/-- The checks of the Payne–Hanek tables. -/
structure TabOK (W : ScpWords) : Prop where
  l0 : W.T0.length = 128
  l1 : W.T1.length = 128
  l2 : W.T2.length = 128
  l3 : W.T3.length = 128
  rows : ∀ b, 147 ≤ b → b ≤ 254 →
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true

private theorem farRed_err (m : Mode) {W : ScpWords} (h : TabOK W) {x : Binary32} (hx : F32.Fin32 x)
    (hbig : 2 ^ 20 ≤ |F32.val x|) :
    ∃ K : ℤ, ((farRed m W x).2.toNat : ℤ) % 128 = K % 128 ∧ Fin64 (farRed m W x).1 ∧
      |F32.val x / Real.pi - K / 64| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 50 ∧
      |val (farRed m W x).1 - (F32.val x / Real.pi - K / 64)| ≤
        2 * u * |F32.val x / Real.pi - K / 64| + 1 / 2 ^ 101 := by
  obtain ⟨K, hK, hf, hT, ht⟩ := rowPHM_spec m Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 h.l0 h.l1 h.l2 h.l3 h.rows x hx hbig
  have hw := F32.bits32_lt x
  have hs := F32.val_word_sign x hx
  unfold farRed
  dsimp only
  generalize rowPHM m W.T0 W.T1 W.T2 W.T3 (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = p at *
  rw [F32.word32_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split_ifs with h1
  · have h0 := hs.1 h1
    rw [abs_of_nonneg h0] at hT ht
    exact ⟨K, by omega, hf, hT, ht⟩
  · have h0 := hs.2.1 (not_lt.1 h1)
    rw [abs_of_nonpos h0] at hT ht
    have e : F32.val x / Real.pi - ((-K : ℤ) : ℝ) / 64 = -(-F32.val x / Real.pi - K / 64) := by push_cast; ring
    refine ⟨-K, ?_, neg_fin hf, ?_, ?_⟩
    · rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
      have := p.2.isLt
      omega
    · rw [e, abs_neg]; exact hT
    · rw [e, abs_neg, val_neg hf, show ∀ a b : ℝ, -a - -b = -(a - b) from fun a b => by ring, abs_neg]; exact ht

/-- The errors added up: `V` the function, `S` the sine at the rounded `r`, `y` the kernel's value. -/
private theorem budget {y S V ρ R p e : ℝ} (hp0 : 0 < p) (hp : p ≤ 4) (h1 : |y - S| ≤ 10 / 2 ^ 53 * |S| + e)
    (h2 : |S - V| ≤ p * |R - ρ|) (h3 : |R - ρ| ≤ 1 / 2 ^ 52 * |ρ| + 1 / 2 ^ 101) (h4 : p * |ρ| ≤ 2 * |V|)
    (h6 : 1 / 2 ^ 32 ≤ |V|) (he : e ≤ 1 / 2 ^ 190) :
    |y - V| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |V| := by
  have a := mul_le_mul_of_nonneg_left h3 hp0.le
  have b : p * (1 / 2 ^ 101) ≤ 4 * (1 / 2 ^ 101) := mul_le_mul_of_nonneg_right hp (by positivity)
  have c := abs_sub_abs_le_abs_sub S V
  have d := abs_sub_le y S V
  linarith only [a, b, c, d, h1, h2, h4, h6, he]

/-- **The value before the last rounding**, from `2^20` up; `hV0` by `Mathri.Sin.scpKer_spec`. -/
theorem farK_err (m : Mode) (c : Bool) {W : ScpWords} (h : TabOK W) {x : Binary32} (hx : F32.Fin32 x)
    (hbig : 2 ^ 20 ≤ |F32.val x|) (hV0 : 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)|) : Fin64 (farK m c W x) ∧
      |val (farK m c W x) - scpFun c (F32.val x)| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun c (F32.val x)| := by
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := farRed_err m h hx hbig
  unfold farK
  generalize farRed m W x = q at *
  obtain ⟨r, k⟩ := q
  dsimp only at *
  set X := F32.val x
  set ρ := X / Real.pi - K / 64 with hρd
  have hp := Real.pi_pos
  set j := (if c then k + 32#32 else k).toNat % 128 with hj
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (kerI c k).toNat = 8 * j := by
    rw [kerI, BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  have hu2 : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  rw [hu2] at hRρ
  have hRb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val r) ρ
    linarith only [a, hRρ, hρ]
  obtain ⟨kf, ke⟩ := ksinM_err m hi hj128 hR hRb
  have hV : Real.sin (Real.pi * (j / 64 + ρ)) = scpFun c X := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if c then 32 else 0) - 128 * t :=
      ⟨(K + (if c then 32 else 0)) / 128, by
        rw [hj]; cases c
        · simp only [Bool.false_eq_true, ite_false]; push_cast; omega
        · simp only [ite_true]; rw [BitVec.toNat_add, show (32#32).toNat = 32 from rfl]; push_cast; omega⟩
    have hjr : (j : ℝ) = K + (if c then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    have e : Real.pi * (j / 64 + ρ) = X + (if c then Real.pi / 2 else 0) - t * (2 * Real.pi) := by
      rw [hjr, hρd]
      cases c <;> norm_num <;> field_simp <;> ring
    rw [e, Real.sin_sub_int_mul_two_pi, scpFun]
    cases c
    · simp
    · simp [Real.sin_add_pi_div_two]
  have hφ := phi_le_sin hj128 (hρ.trans (by norm_num))
  rw [hV] at hφ
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val r)) (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hη : 200 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  exact ⟨kf, budget hp Real.pi_le_four ke hLip hRρ hφ hV0 hη⟩

/-! ## Correct rounding -/

/-- At the word `w` the kernel rounds in the mode `m` as that of the CellPoly program, unless it is an exception. -/
noncomputable def farSame (m : Mode) (c : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) (w : ℕ) : Bool :=
  scpHasExc E w || ExecFloat.Binary.toNatBits (rndM m (farK m c W (ExecFloat.Binary.ofNatBits w))) ==
    ExecFloat.Binary.toNatBits (rndM m (scpKerM m c W (ExecFloat.Binary.ofNatBits w)))

/-- `farSame` at every listed input from `2^20` up, and at its negative. -/
noncomputable def farNearOK (m : Mode) (c : Bool) (W : ScpWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < 0x49800000) || (farSame m c W E p.1 && farSame m c W E (p.1 + 2 ^ 31))

private theorem cpExc_hit (m : Mode) {E : List (ℕ × ℕ)} {ux : BitVec 32} {p : ℕ × ℕ} (hp : p ∈ E)
    (h : ux = BitVec.ofNat 32 p.1) (k k' : Binary32) : cpExc m E ux k = cpExc m E ux k' := by
  induction E with
  | nil => exact absurd hp (by simp)
  | cons q E ih =>
    simp only [cpExc, List.foldr_cons]
    split_ifs with hq
    · rfl
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd h hq
      · exact ih hp

private theorem far_isRound {c : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ}
    {a : ScpAcc} {b : ℚ} {rest : List ℚ} (h : ScpOK c W E H near cq a b rest) (hax : ScpCell c near) (m : Mode)
    (hN : farNearOK m c W E near = true) {x : Binary32} (hx : F32.Fin32 x)
    (hb : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000) :
    F32.IsRound m (scpFun c (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (farK m c W x))) := by
  have hbig : 2 ^ 20 ≤ |F32.val x| := by
    have b := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
    rw [show F32.wordAbs32 0x49800000 = 2 ^ 20 by norm_num [F32.wordAbs32]] at b
    rcases (not_lt.1 hb).lt_or_eq with h | h
    exacts [(b.2.2 h).le, (b.2.1 h.symm).ge]
  have hlo : 1 / 4096 ≤ |F32.val x| := le_trans (by norm_num) hbig
  have hold := scp_main h hax m hx (by omega)
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (farK m c W x)) with
    ⟨he, hnE⟩ | ⟨p, hp, hpe, -⟩
  · rw [he]
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      have h0 := (scpKer_spec h.ker m c hx hlo).2.2
      obtain ⟨fy, err⟩ := farK_err m c ⟨h.ker.l0, h.ker.l1, h.ker.l2, h.ker.l3, h.ker.rows⟩ hx hbig h0
      exact cell_isRound hax m hx hlo fy h0 err hl
    | some n =>
      have hm := List.all_eq_true.1 hN _ (F32.lookup_mem hl)
      have hexc : scpHasExc E (ExecFloat.Binary.toNatBits x) = false := by
        unfold scpHasExc
        rw [List.any_eq_false]
        intro p hp e
        rw [beq_iff_eq] at e
        exact hnE p hp (by rw [e])
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hb, false_or] at hm
      have hx' : farSame m c W E (ExecFloat.Binary.toNatBits x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hl | hl
        · rw [Nat.mod_eq_of_lt hl] at hm; exact hm.1
        · have hw := F32.bits32_lt x
          rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega] at hm
          exact hm.2
      rw [farSame, hexc, Bool.false_or, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hx'
      have e := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hx'
      simp only [ExecFloat.Binary.ofNatBits_toNatBits] at e
      rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (scpKerM m c W x)) with
        ⟨he', -⟩ | ⟨p, hp, hpe, -⟩
      · rw [e, ← he']; exact hold
      · exact absurd hpe (hnE p hp)
  · rw [cpExc_hit m hp hpe _ (rndM m (scpKerM m c W x))]
    exact hold

/-- The function in the mode `m`: `Mathri.Sin.scpF` with this kernel. -/
noncomputable def laneF (m : Mode) (c : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpTiny).toNat then
      if ux &&& 0x7fffffff#32 = 0#32 then
        (if c then ExecFloat.Binary.ofNatBits 0x3f800000 else x)
      else if c then rndM m (f64w wcpCosTiny)
      else rndM m (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m)
    else cpExc m E ux (rndM m (lnK m c W x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- Where the kernel does not run it is `scpF`. -/
private theorem laneF_eq (m : Mode) (c : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∨ ¬ F32.Fin32 x) : laneF m c W E x = scpF m c W E x := by
  unfold laneF scpF
  dsimp only
  rw [F32.ax_toNat, show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl, show (0x7f800000#32).toNat = 0x7f800000 from rfl]
  rcases h with h | h
  · simp only [h, ite_true]
  · have hn : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := fun hc => h (F32.fin_of_magword hc)
    simp only [hn, ite_false]

private theorem laneF_isRound {c : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ}
    {a : ScpAcc} {b : ℚ} {rest : List ℚ} (h : ScpOK c W E H near cq a b rest) (hax : ScpCell c near) (m : Mode)
    (hN : dirNearOK m c W E near = true) (hF : farNearOK m c W E near = true) {x : Binary32} (hx : F32.Fin32 x)
    (hs : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (scpFun c (F32.val x)) (laneF m c W E x) := by
  have hfin := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  unfold laneF lnK
  dsimp only
  rw [F32.ax_toNat, show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    show (BitVec.ofNat 32 wcpBig).toNat = 0x49800000 from rfl]
  simp only [hfin, hs, ite_true, ite_false]
  split_ifs with hb
  · refine dir_isRound h hax m hN ?_
    unfold dirIn
    rw [BitVec.toNat_sub, F32.ax_toNat]
    have h1 : (0x39800000#32).toNat = 0x39800000 := rfl
    have h2 : (0x10000000#32).toNat = 0x10000000 := rfl
    omega
  · exact far_isRound h hax m hF hx hb

/-- **`sinf`** in the mode `m`. -/
theorem laneF_sin {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ}
    {rest : List ℚ} (h : ScpOK false W E H near cq a b rest) (hax : ScpCell false near) (m : Mode)
    (hN : dirNearOK m false W E near = true) (hF : farNearOK m false W E near = true) : SinSpec32RM m (laneF m false W E) := by
  have g := scpF_sin h hax m
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
    · rw [laneF_eq m false W E (.inl hs)]; exact g.1 x hx h0
    · exact laneF_isRound h hax m hN hF hx hs
  · rw [laneF_eq m false W E (.inr hx)]; exact g.2.1 x hx
  · rw [laneF_eq m false W E (.inl ?_)]
    · exact g.2.2 x hx h0
    · by_contra hc; exact (F32.val_word_sign x hx).2.2.1 (by omega) h0

/-- **`cosf`** in the mode `m`. -/
theorem laneF_cos {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ}
    {rest : List ℚ} (h : ScpOK true W E H near cq a b rest) (hax : ScpCell true near) (m : Mode)
    (hN : dirNearOK m true W E near = true) (hF : farNearOK m true W E near = true) : CosSpec32RM m (laneF m true W E) := by
  have g := scpF_cos h hax m
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
    · rw [laneF_eq m true W E (.inl hs)]; exact g.1 x hx
    · exact laneF_isRound h hax m hN hF hx hs
  · rw [laneF_eq m true W E (.inr hx)]; exact g.2 x hx

end Mathri.Special.Sincos
