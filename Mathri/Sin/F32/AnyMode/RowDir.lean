/-
`sinf` and `cosf` in the directed modes on the row kernel, for `2^-12 ≤ |x| < 2^20` (docs/sinf.md):

    k, r = the reduction (`Mathri.Sin.Row.rdM`)
    rnd(ksinM(8·((k (+ 32 for cos)) mod 128), r))

behind the exceptions of the CellPoly program (`Mathri.CellPoly.cpExc`, the same table). Every other `x` runs another
program `g`.

The value before the last rounding is within `22·2^-53` of the function, relative (`kerD_err`), inside the axioms
`sinf_cell` and `cosf_cell` (`2^-48`); at each of their listed inputs it is evaluated, and rounds as the kernel of the
CellPoly program does (`dirNearOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Sin.F32.AnyMode.Row
public import Mathri.Sin.F32.CR.CellPoly.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Hard
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathri.Tan.F32.Lower

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program (`c`: the cosine) -/

/-- The first entry of the row. -/
def kerI (c : Bool) (k : BitVec 32) : BitVec 32 := ((if c then k + 32#32 else k) &&& 127#32) <<< 3

/-- The value before the last rounding. -/
def kerD (m : Mode) (c : Bool) (x : Binary32) : Binary64 :=
  let q := rdM m 0x40345f306dc9c883 0x3f90000000000000 x
  ksinM m (kerI c q.2) q.1

/-- `2^-12 ≤ |x| < 2^20`, on the word. -/
def dirIn (ux : BitVec 32) : Prop := ((ux &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x10000000#32).toNat

instance (ux : BitVec 32) : Decidable (dirIn ux) := by unfold dirIn; infer_instance

/-- The function in the mode `m`, over `g`. -/
def dirF (m : Mode) (c : Bool) (E : List (ℕ × ℕ)) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if dirIn ux then
    cpExc m E ux (rndM m (kerD m c x))
  else g x

/-- The kernel in the context `[ux, x]`. -/
def kerDIR (c : Bool) : Exp [.u32, .f32] .f32 :=
  rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
    (.note (.rem "The kernel on row k mod 128, eight words each, for cos a quarter turn on.") <|
     .let_ "i8" (.shl (.and (if c then .iadd (v# 1) (.word 32#32) else v# 1) (.word 127#32)) 3)
      (.rnd ksinIR))

/-- The program. -/
def dirIR (c : Bool) (E : List (ℕ × ℕ)) (H : ExHash) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .note (.rem "The directed modes, 2^-12 <= |x| < 2^20; other x go to the general program.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (cpExcIR H E (kerDIR c))
    (g.cold cold (v# 1)))

private theorem kerDIR_evalM (m : Mode) (c : Bool) (ux : BitVec 32) (x : Binary32) :
    (kerDIR c).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = rndM m (kerD m c x) := by
  rw [kerDIR, rdIR_evalM m _ _ _ _ _ x rfl]
  cases c <;> rfl

theorem dirIR_runM (m : Mode) (c : Bool) {E : List (ℕ × ℕ)} {H : ExHash} (hok : cpHashOK H E = true)
    (g : Fn1) (cold name : String) : (⟨name, dirIR c E H g cold⟩ : Fn1).runM m = dirF m c E (g.runM m) := by
  funext x
  unfold Fn1.runM dirIR dirF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  change (if dirIn _ then _ else _) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h, ite_eq_left h, cpExcIR_evalM m hok, kerDIR_evalM]
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-! ## The value -/

theorem dirIn_spec {x : Binary32} (h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.Fin32 x ∧ ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000 ∧
      1 / 4096 ≤ |F32.val x| ∧ |F32.val x| < 1048576 := by
  have hw := F32.bits32_lt x
  have h' : (ExecFloat.Binary.toNatBits x % 2 ^ 31 + (2 ^ 32 - 0x39800000)) % 2 ^ 32 < 0x10000000 := by
    unfold dirIn at h
    rw [BitVec.toNat_sub, F32.ax_toNat] at h
    simpa [Nat.add_comm] using h
  have h1 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000 := by omega
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  have a := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have b := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
  have e1 : F32.wordAbs32 0x39800000 = 1 / 4096 := by norm_num [F32.wordAbs32]
  have e2 : F32.wordAbs32 0x49800000 = 1048576 := by norm_num [F32.wordAbs32]
  rw [e1] at a; rw [e2] at b
  refine ⟨hx, by omega, h2, ?_, b.1 h2⟩
  rcases h1.lt_or_eq with h | h
  · exact (a.2.2 h).le
  · exact (a.2.1 h.symm).ge

/-- The errors added up: `V` the function, `S` the sine at the rounded `r`, `y` the kernel's value. -/
private theorem budget {y S V ρ R X p e : ℝ} (hp0 : 0 < p) (hp : p ≤ 4) (h1 : |y - S| ≤ 10 / 2 ^ 53 * |S| + e)
    (h2 : |S - V| ≤ p * |R - ρ|) (h3 : |R - ρ| ≤ 1.001 / 2 ^ 51 * |ρ| + |X| / 2 ^ 105) (h4 : p * |ρ| ≤ 2 * |V|)
    (h5 : |X| ≤ 1048576) (h6 : 1 / 2 ^ 32 ≤ |V|) (he : e ≤ 1 / 2 ^ 190) :
    |y - V| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |V| := by
  have a := mul_le_mul_of_nonneg_left h3 hp0.le
  have b : p * (|X| / 2 ^ 105) ≤ 4 * (|X| / 2 ^ 105) := mul_le_mul_of_nonneg_right hp (by positivity)
  have c := abs_sub_abs_le_abs_sub S V
  have d := abs_sub_le y S V
  linarith only [a, b, c, d, h1, h2, h4, h5, h6, he]

/-- **The value before the last rounding.** -/
theorem kerD_err (m : Mode) (c : Bool) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) : Fin64 (kerD m c x) ∧ 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)| ∧
      |val (kerD m c x) - scpFun c (F32.val x)| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun c (F32.val x)| := by
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := rdM_err m rdOK_64 hx hlo hhi
  obtain ⟨l1, l2, -⟩ := Mathri.Tan.f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo) (by norm_num; exact hhi)
  have hV0 : 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)| := by cases c <;> [exact l1; exact l2]
  unfold kerD
  dsimp only
  generalize rdM m 0x40345f306dc9c883 0x3f90000000000000 x = q at *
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
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val r) ρ
    linarith only [a, hRρ, hρ', hhi]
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
  have hφ := phi_le_sin hj128 (hρ'.trans (by norm_num))
  rw [hV] at hφ
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val r)) (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hη : 200 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  exact ⟨kf, hV0, budget hp Real.pi_le_four ke hLip hRρ hφ hhi.le hV0 hη⟩

/-! ## Correct rounding -/

/-- A value within `(2^-48 - 2^-60)·|f|` of `f ≠ 0` rounds as `f`, unless the axiom lists the input. -/
theorem cell_isRound {c : Bool} {near : List (ℕ × ℕ)} (hax : ScpCell c near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) {y : Binary64} (fy : Fin64 y) (h0 : 1 / 2 ^ 32 ≤ |scpFun c (F32.val x)|)
    (he : |val y - scpFun c (F32.val x)| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun c (F32.val x)|)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none) :
    F32.IsRound m (scpFun c (F32.val x)) (rndM m y) := by
  have hF := hax _ (F32.abs_fin hx) (by rw [F32.val_abs hx]; linarith only [hlo])
  rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 by
    rw [F32.toNatBits_abs, F32.ax_toNat], F32.val_abs hx, scpFun_abs] at hF
  have hf1 : |scpFun c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  generalize scpFun c (F32.val x) = f at *
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨b1, b2⟩ := abs_le.1 he
  have hs : (val y < 0 ↔ f < 0) ∧ val y ≠ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
    · rw [abs_of_neg hn] at b2
      have : val y < 0 := by linarith only [b2, hn]
      exact ⟨⟨fun _ => hn, fun _ => this⟩, this.ne⟩
    · rw [abs_of_pos hp] at b1
      have : 0 < val y := by linarith only [b1, hp]
      exact ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩, this.ne'⟩
  have a1 := abs_sub_abs_le_abs_sub (val y) f
  have a2 := abs_sub_abs_le_abs_sub f (val y)
  rw [abs_sub_comm] at a2
  have hmax : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rw [hl] at hF
  obtain ⟨n, f1, f2⟩ := hF
  exact F32.isRound_of_cell_signed m n fy hs.2 hs.1 (by linarith only [a1, he, hf1, hmax, hf0])
    (by linarith only [f1, a2, he, hf0]) (by linarith only [f2, a1, he, hf0]) (by linarith only [f1, hf0])
    (by linarith only [f2, hf0])

/-- At the word `w` the kernel rounds in the mode `m` as that of the CellPoly program, unless it is an exception. -/
noncomputable def dirSame (m : Mode) (c : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) (w : ℕ) : Bool :=
  scpHasExc E w || ExecFloat.Binary.toNatBits (rndM m (kerD m c (ExecFloat.Binary.ofNatBits w))) ==
    ExecFloat.Binary.toNatBits (rndM m (scpKerM m c W (ExecFloat.Binary.ofNatBits w)))

/-- `dirSame` at every listed input of the range, and at its negative. -/
noncomputable def dirNearOK (m : Mode) (c : Bool) (W : ScpWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x49800000 ≤ p.1) || (dirSame m c W E p.1 && dirSame m c W E (p.1 + 2 ^ 31))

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

/-- **The range of the kernel**, in any mode. -/
theorem dir_isRound {c : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ}
    {a : ScpAcc} {b : ℚ} {rest : List ℚ} (h : ScpOK c W E H near cq a b rest) (hax : ScpCell c near) (m : Mode)
    (hN : dirNearOK m c W E near = true) {x : Binary32}
    (hin : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.IsRound m (scpFun c (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerD m c x))) := by
  obtain ⟨hx, hs, hs2, hlo, hhi⟩ := dirIn_spec hin
  have hold := scp_main h hax m hx hs
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerD m c x)) with
    ⟨he, hnE⟩ | ⟨p, hp, hpe, -⟩
  · rw [he]
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      obtain ⟨fy, h0, err⟩ := kerD_err m c hx hlo hhi
      exact cell_isRound hax m hx hlo fy h0 err hl
    | some n =>
      have hm := List.all_eq_true.1 hN _ (F32.lookup_mem hl)
      have hexc : scpHasExc E (ExecFloat.Binary.toNatBits x) = false := by
        unfold scpHasExc
        rw [List.any_eq_false]
        intro p hp e
        rw [beq_iff_eq] at e
        exact hnE p hp (by rw [e])
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_le.2 hs2, false_or] at hm
      have hx' : dirSame m c W E (ExecFloat.Binary.toNatBits x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hl | hl
        · rw [Nat.mod_eq_of_lt hl] at hm; exact hm.1
        · have hw := F32.bits32_lt x
          rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega] at hm
          exact hm.2
      rw [dirSame, hexc, Bool.false_or, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hx'
      have e := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hx'
      simp only [ExecFloat.Binary.ofNatBits_toNatBits] at e
      rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (scpKerM m c W x)) with
        ⟨he', -⟩ | ⟨p, hp, hpe, -⟩
      · rw [e, ← he']; exact hold
      · exact absurd hpe (hnE p hp)
  · rw [cpExc_hit m hp hpe _ (rndM m (scpKerM m c W x))]
    exact hold

/-- **`sinf`** in the mode `m`. -/
theorem dirF_sin {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ}
    {rest : List ℚ} (h : ScpOK false W E H near cq a b rest) (hax : ScpCell false near) (m : Mode)
    (hN : dirNearOK m false W E near = true) {g : Binary32 → Binary32} (hg : SinSpec32RM m g) :
    SinSpec32RM m (dirF m false E g) := by
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold dirF <;> dsimp only <;> split_ifs with h1
  · exact dir_isRound h hax m hN h1
  · exact hg.1 x hx h0
  · exact absurd (dirIn_spec h1).1 hx
  · exact hg.2.1 x hx
  · have := (dirIn_spec h1).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this
  · exact hg.2.2 x hx h0

/-- **`cosf`** in the mode `m`. -/
theorem dirF_cos {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ}
    {rest : List ℚ} (h : ScpOK true W E H near cq a b rest) (hax : ScpCell true near) (m : Mode)
    (hN : dirNearOK m true W E near = true) {g : Binary32 → Binary32} (hg : CosSpec32RM m g) :
    CosSpec32RM m (dirF m true E g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold dirF <;> dsimp only <;> split_ifs with h1
  · exact dir_isRound h hax m hN h1
  · exact hg.1 x hx
  · exact absurd (dirIn_spec h1).1 hx
  · exact hg.2 x hx

end Mathri.Sin.Row
