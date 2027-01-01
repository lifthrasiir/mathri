/-
A row that passes `Mathri.Atan.ArcRow.rowOK`, on the values of the program in any mode
(`last1_spec`, `last2_spec`): the result is within `2^-M` relatively of `κ·arcsin x` and `κ·arccos x`.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Last
import Mathri.IR.SL.Sound
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.Atan.Row (cellH cellC coefP coefOK coefP_val forceWs_eq forceAVs_eq)

set_option exponentiation.threshold 2000

/-- What the constants of a function stand for. -/
structure Fam.OK (φ : Fam) (κ : ℝ) : Prop where
  k0 : |κ * 2 ^ 256 - φ.k0| ≤ (φ.ek : ℝ)
  k1 : φ.k0 ≤ 2 ^ 256
  nonneg : 0 ≤ κ
  le_one : κ ≤ 1
  hp : |κ * (π / 2) * 2 ^ 256 - φ.hp| ≤ (φ.eh : ℝ)
  H : coefOK 0 φ.H = true
  H2 : |val (SL.word φ.H)| ≤ 2

theorem coef_val {w : ℕ} (h : coefOK 0 w = true) :
    Fin64 (SL.word w) ∧ ((coefP 1 0 w : ℤ) : ℝ) = val (SL.word w) * SL.S := by
  constructor
  · simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    by_cases hs : w < 2 ^ 63
    · have := (val_ofNatBits_normal false (w / 2 ^ 52 % 2048) (w % 2 ^ 52) (by omega) h3
        (Nat.mod_lt _ (by norm_num))).1
      rwa [show (if false = true then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 + w % 2 ^ 52 = w by
        simp only [Bool.false_eq_true, ite_false]; omega] at this
    · have := (val_ofNatBits_normal true (w / 2 ^ 52 % 2048) (w % 2 ^ 52) (by omega) h3
        (Nat.mod_lt _ (by norm_num))).1
      rwa [show (if true = true then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 + w % 2 ^ 52 = w by
        simp only [ite_true]; omega] at this
  · rw [coefP_val (by norm_num) h, SL.S_eq]; norm_num

private theorem word_zero : Fin64 (SL.word 0) ∧ val (SL.word 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [show SL.word 0 = ExecFloat.Binary.ofNatBits 0 from rfl, v, Rat.cast_zero]⟩

theorem valW_val {w : ℕ} (h : valOK w = true) :
    Fin64 (SL.word w) ∧ ((valW w : ℤ) : ℝ) = val (SL.word w) * SL.S := by
  unfold valOK at h
  unfold valW
  by_cases hw : w = 0
  · subst hw
    obtain ⟨f, v⟩ := word_zero
    exact ⟨f, by simp [v]⟩
  · rw [ite_eq_right hw]
    exact coef_val (by simpa [hw] using h)

private theorem ideal_eq (m : Mode) (c0 c1 c2 c3 c4 c5 r : Binary64) (R : ℝ) :
    (SL.irunM m ops [r, c5, c4, c3, c2, c1, c0] [R, val c5, val c4, val c3, val c2, val c1, val c0]).getD 0 0 =
      val c0 + R * (val c1 + R * (val c2 + R * (val c3 + R * (val c4 + R * val c5)))) := by
  simp only [ops, SL.irunM, SL.Op.idealM, SL.Arg.ideal, List.cons_append, List.nil_append,
    List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The computed polynomial.** -/
theorem polyAV_good (m : Mode) {C H : ℕ} {ws : List ℕ} {P : SL.AV} (h : polyAV C H ws = some P) {ρ : ℝ}
    (hρ : cfg.Ok ρ) {a : Binary64} (fa : Fin64 a) (ha : |val a| * 2048 ≤ C + H) {n : ℤ}
    (hn : val a * 2 ^ 29 = n) :
    P.Good ρ ((SL.runM m ops (a :: ([5, 4, 3, 2, 1, 0].map fun k => SL.word (ws.getD k 0)))).getD 0 (SL.word 0))
      (polyR ws (val a)) := by
  simp only [polyAV, Option.bind_eq_bind, Option.bind_eq_some_iff, forceAVs_eq, absRunMF_eq] at h
  obtain ⟨ts, hts, rs, hrun, hhd⟩ := h
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.some.injEq] at hts
  obtain ⟨a5, g5, l5, ⟨a4, g4, l4, ⟨a3, g3, l3, ⟨a2, g2, l2, ⟨a1, g1, l1, ⟨a0, g0, l0, e0, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hts
  subst e0
  cases rs with
  | nil => simp at hhd
  | cons r rs =>
    obtain rfl : r = P := by simpa using hhd
    have hA : ({ m := (C + H) * 2 ^ 245, l := 0, e := 0, p := 0, g := 29 } : SL.AV).Good ρ a (val a) := by
      refine ⟨fa, ⟨?_, ?_, ?_, fun _ => ⟨n, hn⟩⟩⟩
      · rw [SL.S_eq, pow_zero, mul_one]; push_cast
        have := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ 2 ^ 245)
        exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by norm_num)))
      · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) SL.S_pos.le
      · simp
    have G : SL.Goods ρ [_, a5, a4, a3, a2, a1, a0]
        [a, SL.word (ws.getD 5 0), SL.word (ws.getD 4 0), SL.word (ws.getD 3 0), SL.word (ws.getD 2 0),
          SL.word (ws.getD 1 0), SL.word (ws.getD 0 0)]
        [val a, val (SL.word (ws.getD 5 0)), val (SL.word (ws.getD 4 0)), val (SL.word (ws.getD 3 0)),
          val (SL.word (ws.getD 2 0)), val (SL.word (ws.getD 1 0)), val (SL.word (ws.getD 0 0))] :=
      ⟨hA, SL.cst_good _ g5, SL.cst_good _ g4, SL.cst_good _ g3, SL.cst_good _ g2, SL.cst_good _ g1,
        SL.cst_good _ g0, trivial⟩
    have := SL.goods_get (SL.absRunM_good m hρ ops G hrun) (i := 0) rfl
    rw [ideal_eq] at this
    exact this

theorem cfg_ok {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 - 1 / 2 ^ 24) : cfg.Ok (√(1 - a)) where
  nonneg := Real.sqrt_nonneg _
  le_one := Real.sqrt_le_one.2 (by linarith only [h0])
  le := by
    rw [SL.S_eq]
    have := Real.sqrt_le_one.2 (by linarith only [h0] : 1 - a ≤ 1)
    simp only [cfg]; push_cast
    linarith only [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 256)]
  low := .inr (by
    have : 1 / 2 ^ 12 ≤ √(1 - a) := Real.le_sqrt_of_sq_le (by norm_num at h1 ⊢; linarith only [h1])
    have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 12)
    simp only [cfg]; norm_num at this ⊢; linarith only [this])

private theorem hp_bounds {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) :
    κ * (π / 2) * SL.S ≤ φ.hp + φ.eh ∧ φ.hp - φ.eh ≤ κ * (π / 2) * SL.S := by
  have := abs_le.1 hφ.hp
  rw [SL.S_eq]
  constructor <;> linarith only [this.1, this.2]

/-- The bounds that a row's check uses. -/
theorem range {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) {H C θ v Hi : ℕ} (hHC : H ≤ C)
    (hv : slopeOK C v = true)
    (hHi : Hi = if slopeOK (C + H) (2 * v) then asinHi φ H θ (2 * v) else φ.hp + φ.eh)
    (hA : ArcCell.anchorOK (((C : ℤ) : ℚ) / 2048) (θ / 2 ^ 110) ((θ + 1) / 2 ^ 110) 40 = true) {x : ℝ}
    (hx : |x| ≤ 1) {a : ℝ} (ha : (C + H * x) / 2048 = a) :
    (asinLo φ H θ v : ℝ) ≤ κ * arcsin a * SL.S ∧ κ * arcsin a * SL.S ≤ Hi := by
  obtain ⟨h1, h2⟩ := asin_bounds (v2 := 2 * v) hHC hv hA hφ.k0 hφ.nonneg hx
  rw [ha, ← SL.S_eq] at h1 h2
  refine ⟨h1, ?_⟩
  rw [hHi]
  split_ifs with hs
  · exact h2 hs
  · push_cast
    refine le_trans ?_ (hp_bounds hφ).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.arcsin_le_pi_div_two a)
      hφ.nonneg) SL.S_pos.le

private theorem natAbs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem abs_mulS (z : ℝ) : |z| * SL.S = |z * SL.S| := by
  rw [abs_mul, abs_of_pos SL.S_pos]

/-- **The first form**: `u = s·a`, `d = ±0`. -/
theorem last1_spec (m : Mode) {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) {H C E Lo Hi : ℕ} {P : SL.AV}
    (h : last1 φ H C P E Lo Hi = true) {a s q : ℝ} (hs : s = 1 ∨ s = -1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 - 1 / 2 ^ 24) (haC : a * 2048 ≤ C + H)
    (hq : |a * q + κ * arcsin a| * SL.S ≤ E + slack1 φ)
    (hr : (Lo : ℝ) ≤ κ * arcsin a * SL.S ∧ κ * arcsin a * SL.S ≤ Hi) {u p d : Binary64}
    (hp : P.Good (√(1 - a)) p q) (fu : Fin64 u) (vu : val u = s * a) (fd : Fin64 d) (vd : val d = 0) :
    (Fin64 (ExecFloat.Binary.fma (-u) p d m) ∧
      |val (ExecFloat.Binary.fma (-u) p d m) - κ * arcsin (s * a)| ≤ 1 / 2 ^ φ.M * |κ * arcsin (s * a)|) ∧
    (Fin64 (ExecFloat.Binary.fma u p (ExecFloat.Binary.sub (SL.word φ.H) d m) m) ∧
      |val (ExecFloat.Binary.fma u p (ExecFloat.Binary.sub (SL.word φ.H) d m) m) - κ * arccos (s * a)| ≤
        1 / 2 ^ φ.M * |κ * arccos (s * a)|) := by
  simp only [last1, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hS := SL.S_pos
  have hc := cfg_ok ha0 ha1
  have ss : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hU : ({ m := (C + H) * 2 ^ 245, l := 0, e := 0, p := 0, g := 1074 } : SL.AV).Good (√(1 - a)) u (s * a) := by
    refine ⟨fu, ⟨?_, ?_, ?_, fun hg => absurd hg (by norm_num)⟩⟩
    · rw [abs_mul, ss, one_mul, abs_of_nonneg ha0, SL.S_eq, pow_zero, mul_one]; push_cast
      have := mul_le_mul_of_nonneg_right haC (by positivity : (0 : ℝ) ≤ 2 ^ 245)
      exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by norm_num)))
    · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hS.le
    · rw [vu]; simp
  have hA0 : 0 ≤ κ * arcsin a := mul_nonneg hφ.nonneg (Real.arcsin_nonneg.2 ha0)
  have hsin : arcsin (s * a) = s * arcsin a := by
    rcases hs with rfl | rfl <;> simp [Real.arcsin_neg]
  have abF : |κ * arcsin (s * a)| = κ * arcsin a := by
    rw [hsin, show κ * (s * arcsin a) = s * (κ * arcsin a) by ring, abs_mul, ss, one_mul, abs_of_nonneg hA0]
  obtain ⟨fH, vH⟩ := coef_val hφ.H
  have hq' : |s * (a * q + κ * arcsin a)| * SL.S ≤ E + slack1 φ := by
    rw [abs_mul, ss, one_mul]; exact hq
  constructor
  · refine lastOK_spec m h1 hc ⟨neg_fin hU.1, by rw [val_neg hU.1]; exact hU.2.neg⟩ hp fd ?_ ?_ ?_
    · rw [pow_zero, mul_one, vd, hsin, zero_add, show -(s * a) * q - κ * (s * arcsin a) =
        -(s * (a * q + κ * arcsin a)) by ring, abs_neg]
      push_cast; exact hq'
    · rw [abF, pow_zero, mul_one]; exact hr.2
    · rw [abF, pow_zero, mul_one]; exact hr.1
  · have hHd : Fin64 (ExecFloat.Binary.sub (SL.word φ.H) d m) ∧ val (ExecFloat.Binary.sub (SL.word φ.H) d m) = val (SL.word φ.H) := by
      have hg : OnGrid (val (SL.word φ.H) - val d) := by rw [vd, sub_zero]; exact onGrid_val fH
      have hb : |val (SL.word φ.H) - val d| ≤ 2 ^ (1023 : ℤ) := by
        rw [vd, sub_zero]
        have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact hφ.H2.trans ((zpow_one (2 : ℝ)).ge.trans h2)
      obtain ⟨f, v⟩ := subM_exact m fH fd hb hg
      exact ⟨f, by rw [v, vd, sub_zero]⟩
    have hac : κ * arccos (s * a) = κ * (π / 2) - s * (κ * arcsin a) := by
      rw [Real.arccos, hsin]; ring
    have h2' : |s * (κ * arcsin a)| = κ * arcsin a := by rw [abs_mul, ss, one_mul, abs_of_nonneg hA0]
    obtain ⟨g1, g2⟩ := abs_le.1 h2'.le
    obtain ⟨p1, p2⟩ := hp_bounds hφ
    have hge : 0 ≤ κ * arccos (s * a) := mul_nonneg hφ.nonneg (Real.arccos_nonneg _)
    have g1' := mul_le_mul_of_nonneg_right g1 hS.le
    have g2' := mul_le_mul_of_nonneg_right g2 hS.le
    refine lastOK_spec m h2 hc hU hp hHd.1 ?_ ?_ ?_
    · rw [pow_zero, mul_one, hHd.2, hac]
      push_cast
      have e : val (SL.word φ.H) + s * a * q - (κ * (π / 2) - s * (κ * arcsin a)) =
          s * (a * q + κ * arcsin a) + (val (SL.word φ.H) - κ * (π / 2)) := by ring
      rw [e]
      have e3 : |val (SL.word φ.H) - κ * (π / 2)| * SL.S ≤ ((coefP 1 0 φ.H - φ.hp).natAbs : ℕ) + φ.eh := by
        rw [natAbs_cast, abs_mulS]; push_cast; rw [vH]
        have := hφ.hp
        rw [← SL.S_eq] at this
        have t := abs_sub_le (val (SL.word φ.H) * SL.S) (φ.hp : ℝ) (κ * (π / 2) * SL.S)
        rw [abs_sub_comm (φ.hp : ℝ)] at t
        rw [sub_mul]; linarith only [t, this]
      have t := mul_le_mul_of_nonneg_right (abs_add_le (s * (a * q + κ * arcsin a))
        (val (SL.word φ.H) - κ * (π / 2))) hS.le
      linarith only [t, e3, hq']
    · rw [abs_of_nonneg hge, pow_zero, mul_one, hac]; push_cast
      linarith only [g1', hr.2, p1]
    · rw [abs_of_nonneg hge, pow_zero, mul_one, hac]
      by_cases ht : φ.eh + Hi ≤ φ.hp
      · rw [Nat.cast_sub ht]; push_cast; linarith only [g2', hr.2, p2]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, ← hac]; exact mul_nonneg hge hS.le

/-- `RN(√(1 - a))` with the bounds of `r`, the rounding of bounds `b` of `√(1 - a)`. -/
private theorem root_good (m : Mode) {b r : SL.AV} (hr : b.rndM cfg = some r) {a s : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : cfg.Ok (√(1 - a))) (hb : b.Holds (√(1 - a)) (√(1 - a)) (√(1 - a))) {u f : Binary64}
    (fu : Fin64 u) (vu : val u = s * val f)
    (vf : val f = Formats.BinaryInterchange.Model.roundAt fmt (√(1 - a)) m) :
    r.Good (√(1 - a)) u (s * √(1 - a)) ∧ r.p = b.p := by
  obtain ⟨-, h, hp, -⟩ := SL.rndM_holds m hc hb hr
  refine ⟨⟨fu, ?_⟩, hp⟩
  rw [vu, vf]
  rcases hs with rfl | rfl
  · simpa using h
  · simpa using h.neg

/-- The word of `H - D` and what it stands for, in round-to-nearest. -/
private theorem subW_val {H d : ℕ} (h : valOK (subW H d) = true) :
    Fin64 (SL.word H - SL.word d) ∧
      ((valW (subW H d) : ℤ) : ℝ) = val (SL.word H - SL.word d) * SL.S := by
  have e : SL.word (subW H d) = SL.word H - SL.word d := by
    unfold SL.word subW; exact ExecFloat.Binary.ofNatBits_toNatBits _
  have := valW_val h
  rwa [e] at this

/-- `H - d` in any mode, when it is exact in round-to-nearest. -/
private theorem subW_valM (m : Mode) {H d : ℕ} (hH : Fin64 (SL.word H)) (hd : Fin64 (SL.word d))
    (h2 : |val (SL.word H)| ≤ 2) (h4 : |val (SL.word d)| ≤ 4) (h : valOK (subW H d) = true)
    (he : ((valW (subW H d) : ℤ) : ℝ) = (val (SL.word H) - val (SL.word d)) * SL.S) :
    Fin64 (ExecFloat.Binary.sub (SL.word H) (SL.word d) m) ∧
      ((valW (subW H d) : ℤ) : ℝ) = val (ExecFloat.Binary.sub (SL.word H) (SL.word d) m) * SL.S := by
  obtain ⟨f, v⟩ := subW_val h
  have e : val (SL.word H - SL.word d) = val (SL.word H) - val (SL.word d) :=
    mul_right_cancel₀ SL.S_pos.ne' (v.symm.trans he)
  have hb : |val (SL.word H) - val (SL.word d)| ≤ 2 ^ (1023 : ℤ) := by
    have h3 : (2 : ℝ) ^ (3 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have t := abs_sub (val (SL.word H)) (val (SL.word d))
    norm_num at h3 ⊢
    linarith only [t, h2, h4, h3]
  obtain ⟨f', v'⟩ := subM_exact m hH hd hb (e ▸ onGrid_val f)
  exact ⟨f', by rw [v', he]⟩

private theorem sm_ge {H C : ℕ} {sm : ℕ} (h : (2048 + H - C) * 2 ^ 512 ≤ sm * sm * 2048) (hC : C ≤ 2048)
    {a : ℝ} (ha : (C : ℝ) - H ≤ a * 2048) : √(1 - a) * SL.S ≤ sm := by
  have h1 : ((2048 : ℝ) + H - C) * 2 ^ 512 ≤ sm * sm * 2048 := by
    have := (Nat.cast_le (α := ℝ)).2 h
    rw [Nat.cast_mul, Nat.cast_sub (by omega : C ≤ 2048 + H)] at this
    push_cast at this; norm_num at this ⊢; linarith only [this]
  have hS := SL.S_pos
  have h2 : √(1 - a) ≤ sm / SL.S := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity), SL.S_eq]
    have h3 : (1 - a) * 2048 * 2 ^ 512 ≤ (2048 + H - C) * 2 ^ 512 :=
      mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)
    have h4 : ((2 : ℝ) ^ 256) ^ 2 = 2 ^ 512 := by rw [← pow_mul]
    rw [h4]; linarith only [h1, h3]
  rwa [le_div_iff₀ hS] at h2

/-- The checks of `last2`, one by one. -/
theorem last2_facts {φ : Fam} {H C E Lo Hi D : ℕ} {X : Cert} {ds : ℤ} {P : SL.AV}
    (h : last2 φ H C X P E Lo Hi D ds = true) : ∃ (sm : ℕ) (U0 U1 : SL.AV),
      (2048 + H - C) * 2 ^ 512 ≤ sm * sm * 2048 ∧ valOK (subW φ.H D) = true ∧
      valOK (subW φ.H (D + 2 ^ 63)) = true ∧ coefOK 0 D = true ∧ exactOK φ.H D = true ∧
      ({ m := sm, l := 0, e := 0, p := 0, g := 1074 } : SL.AV).rndM cfg = some U0 ∧
      ({ m := 2 ^ 256, l := 2 ^ 256, e := 0, p := 1, g := 1074 } : SL.AV).rndM cfg = some U1 ∧
      lastOK φ.M U0 P (SL.up (E * sm) 256 + slack2 φ + (coefP 1 0 D - ds).natAbs) Hi Lo = true ∧
      lastOK φ.M U0 P (SL.up (E * sm) 256 + slack2 φ +
        (valW (subW φ.H (D + 2 ^ 63)) - (φ.hp + ds)).natAbs + φ.eh) (φ.hp + φ.eh + Hi) (φ.hp + Lo - φ.eh) = true ∧
      (if subW φ.H D = 0 ∧ ds = φ.hp then
        lastOK φ.M U1 P (E + 2 ^ 12 * (slack2 φ + φ.eh)) ((U1.mulX P).m + (E + 2 ^ 12 * (slack2 φ + φ.eh)))
          ((U1.mulX P).l - (E + 2 ^ 12 * (slack2 φ + φ.eh)))
      else lastOK φ.M U0 P (SL.up (E * sm) 256 + slack2 φ + (valW (subW φ.H D) - (φ.hp - ds)).natAbs + φ.eh)
        (φ.hp + φ.eh) (φ.hp - (φ.eh + Hi))) = true := by
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hex⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hcD⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, hcn⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨hsm, hcp⟩ := Bool.and_eq_true_iff.1 h
  split at h'
  case h_2 => exact absurd h' (by simp)
  rename_i U0 U1 hU0 hU1
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h'
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
  exact ⟨_, U0, U1, of_decide_eq_true hsm, hcp, hcn, hcD, hex, hU0, hU1, h1, h2, h3⟩

/-- **The second form**: `u = ±RN(√(1 - a))`, `d = ±D`. -/
theorem last2_spec (m : Mode) {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) {H C E Lo Hi D : ℕ} {X : Cert} {ds : ℤ} {P : SL.AV}
    (h : last2 φ H C X P E Lo Hi D ds = true) {a s q : ℝ} (hs : s = 1 ∨ s = -1) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 - 1 / 2 ^ 24) (hC : C ≤ 2048) (haC : (C : ℝ) - H ≤ a * 2048)
    (hq : |√(1 - a) * (SL.S * q) - (ds - κ * (SL.S * arcsin a))| ≤ √(1 - a) * E + slack2 φ)
    (hr : (Lo : ℝ) ≤ κ * arcsin a * SL.S ∧ κ * arcsin a * SL.S ≤ Hi) {u p d f : Binary64}
    (hp : P.Good (√(1 - a)) p q) (fu : Fin64 u) (vu : val u = s * val f)
    (vf : val f = Formats.BinaryInterchange.Model.roundAt fmt (√(1 - a)) m)
    (hd : (s = 1 → d = SL.word D) ∧ (s = -1 → d = SL.word (D + 2 ^ 63))) (fd : Fin64 d)
    (vd : val d = s * val (SL.word D)) :
    (Fin64 (ExecFloat.Binary.fma (-u) p d m) ∧
      |val (ExecFloat.Binary.fma (-u) p d m) - κ * arcsin (s * a)| ≤ 1 / 2 ^ φ.M * |κ * arcsin (s * a)|) ∧
    (Fin64 (ExecFloat.Binary.fma u p (ExecFloat.Binary.sub (SL.word φ.H) d m) m) ∧
      |val (ExecFloat.Binary.fma u p (ExecFloat.Binary.sub (SL.word φ.H) d m) m) - κ * arccos (s * a)| ≤
        1 / 2 ^ φ.M * |κ * arccos (s * a)|) := by
  obtain ⟨sm, U0, U1, hsm, hcp, hcn, hcD, hex, hU0, hU1, h1, h2, h3⟩ := last2_facts h
  clear h
  have hsm := sm_ge hsm hC haC
  have hS := SL.S_pos
  have hc := cfg_ok ha0 ha1
  set R := √(1 - a) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have ss : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨G0, p0⟩ := root_good m hU0 hs hc
    ⟨by rw [abs_of_nonneg hR0, pow_zero, mul_one]; exact hsm,
      by simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) hS.le,
      by simp, fun hg => absurd hg (by norm_num)⟩ fu vu vf
  have p0 : U0.p = 0 := p0
  -- `RqS - (ds - κS·arcsin a)`
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = R * (SL.S * q) - (ds - κ * (SL.S * arcsin a)) := ⟨_, rfl⟩
  rw [← hΔ] at hq
  have hΔ0 : |Δ| ≤ (SL.up (E * sm) 256 : ℕ) + slack2 φ := by
    refine hq.trans (add_le_add_left ?_ _)
    have t1 := SL.up_spec (E * sm) 256
    rw [← SL.S_eq] at t1; push_cast at t1
    have t2 := mul_le_mul_of_nonneg_left hsm (Nat.cast_nonneg (α := ℝ) E)
    refine le_of_mul_le_mul_right ?_ hS
    linarith only [t1, t2]
  have hA0 : 0 ≤ κ * arcsin a := mul_nonneg hφ.nonneg (Real.arcsin_nonneg.2 ha0)
  have hsin : arcsin (s * a) = s * arcsin a := by
    rcases hs with rfl | rfl <;> simp [Real.arcsin_neg]
  have abF : |κ * arcsin (s * a)| = κ * arcsin a := by
    rw [hsin, show κ * (s * arcsin a) = s * (κ * arcsin a) by ring, abs_mul, ss, one_mul, abs_of_nonneg hA0]
  obtain ⟨fD, vD⟩ := coef_val hcD
  obtain ⟨fH, vH⟩ := coef_val hφ.H
  simp only [exactOK, Bool.and_eq_true, decide_eq_true_eq] at hex
  obtain ⟨⟨hD4, hex1⟩, hex2⟩ := hex
  have hD4 : |val (SL.word D)| ≤ 4 := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hD4
    rw [natAbs_cast, vD, ← abs_mulS, Nat.cast_pow, Nat.cast_ofNat] at h1
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hS
    rw [SL.S_eq]; norm_num
  obtain ⟨p1, p2⟩ := hp_bounds hφ
  have hhp := hφ.hp
  rw [← SL.S_eq] at hhp
  constructor
  · -- the arcsine
    refine lastOK_spec m h1 hc ⟨neg_fin G0.1, by rw [val_neg G0.1]; exact G0.2.neg⟩ hp fd ?_ ?_ ?_
    · rw [p0, pow_zero, mul_one, vd, hsin, abs_mulS]
      have e : (s * val (SL.word D) + -(s * R) * q - κ * (s * arcsin a)) * SL.S =
          s * ((((coefP 1 0 D : ℤ) : ℝ) - ds) - Δ) := by rw [vD, hΔ]; ring
      rw [e, abs_mul, ss, one_mul]
      push_cast
      have t := abs_sub (((coefP 1 0 D : ℤ) : ℝ) - ds) Δ
      rw [natAbs_cast]; push_cast
      linarith only [t, hΔ0]
    · rw [abF, p0, pow_zero, mul_one]; exact hr.2
    · rw [abF, p0, pow_zero, mul_one]; exact hr.1
  · have hge : 0 ≤ κ * arccos (s * a) := mul_nonneg hφ.nonneg (Real.arccos_nonneg _)
    rcases hs with rfl | rfl
    · -- `arccos x`, `x > 0`
      have ed := hd.1 rfl
      obtain ⟨fcp, vcp⟩ := subW_valM m fH fD hφ.H2 hD4 hcp
        (by rw [hex1, Int.cast_sub, vH, vD, sub_mul])
      rw [← ed] at fcp vcp
      have hac : κ * arccos (1 * a) = κ * (π / 2) - κ * arcsin a := by rw [one_mul, Real.arccos]; ring
      by_cases hz : subW φ.H D = 0 ∧ ds = φ.hp
      · rw [ite_eq_left hz] at h3
        have hRS : R * SL.S = ((2 ^ 256 : ℕ) : ℝ) * R := by
          rw [SL.S_eq, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
        obtain ⟨G1, q1⟩ := root_good m hU1 (.inl rfl) hc
          ⟨by rw [abs_of_nonneg hR0, pow_one, ← hRS],
            by rw [abs_of_nonneg hR0, pow_one, ← hRS],
            by simp, fun hg => absurd hg (by norm_num)⟩ fu vu vf
        have q1 : U1.p = 1 := q1
        have hpp : P.p = 0 := by
          unfold lastOK at h3; rw [Bool.and_eq_true] at h3; simpa using h3.1
        have hup := SL.mulX_holds hc G1.2 hp.2
        have hupp : (U1.mulX P).p = 1 := by unfold SL.AV.mulX; simp only [q1, hpp]
        have m1 := hup.m
        have l1 := hup.l
        rw [hupp, pow_one, one_mul] at m1 l1
        have v0 : val (ExecFloat.Binary.sub (SL.word φ.H) d m) = 0 := by
          rw [hz.1] at vcp
          have : val (ExecFloat.Binary.sub (SL.word φ.H) d m) * SL.S = 0 := by rw [← vcp]; simp [valW]
          exact (mul_eq_zero.1 this).resolve_right hS.ne'
        have hR1 : 1 ≤ 2 ^ 12 * R := by
          have := hc.low
          rcases this with h0 | h0
          · have : 1 / 2 ^ 12 ≤ √(1 - a) :=
              Real.le_sqrt_of_sq_le (by norm_num at ha1 ⊢; linarith only [ha1])
            rw [← hR, h0] at this; norm_num at this
          · simp only [cfg] at h0; linarith only [h0]
        have herr : |R * q * SL.S - κ * arccos (1 * a) * SL.S| ≤
            ((E + 2 ^ 12 * (slack2 φ + φ.eh) : ℕ) : ℝ) * R := by
          have e : R * q * SL.S - κ * arccos (1 * a) * SL.S = Δ + ((φ.hp : ℝ) - κ * (π / 2) * SL.S) := by
            rw [hac, hΔ, hz.2]; push_cast; ring
          rw [e]
          have t := abs_add_le Δ ((φ.hp : ℝ) - κ * (π / 2) * SL.S)
          rw [abs_sub_comm (φ.hp : ℝ)] at t
          have b0 : (0 : ℝ) ≤ (slack2 φ : ℕ) + φ.eh := by positivity
          have t2 := mul_le_mul_of_nonneg_left hR1 b0
          push_cast
          linarith only [t, t2, hq, hhp]
        refine lastOK_spec m h3 hc G1 hp fcp ?_ ?_ ?_
        · rw [q1, pow_one, v0, zero_add, one_mul, abs_mulS, sub_mul]
          exact herr
        · rw [q1, pow_one, abs_mulS, Nat.cast_add, add_mul]
          have t := abs_sub_abs_le_abs_sub (κ * arccos (1 * a) * SL.S) (R * q * SL.S)
          rw [abs_sub_comm (κ * arccos (1 * a) * SL.S)] at t
          rw [abs_mulS] at m1
          linarith only [t, m1, herr]
        · rw [q1, pow_one, abs_mulS]
          refine SL.sub_mul_le ?_ (abs_nonneg _)
          have t := abs_sub_abs_le_abs_sub (R * q * SL.S) (κ * arccos (1 * a) * SL.S)
          rw [abs_mulS] at l1
          linarith only [t, l1, herr]
      · rw [ite_eq_right hz] at h3
        refine lastOK_spec m h3 hc G0 hp fcp ?_ ?_ ?_
        · rw [p0, pow_zero, mul_one, abs_mulS]
          have e : (val (ExecFloat.Binary.sub (SL.word φ.H) d m) + 1 * R * q - κ * arccos (1 * a)) * SL.S =
              (((valW (subW φ.H D) : ℤ) : ℝ) - (φ.hp - ds)) + Δ + (φ.hp - κ * (π / 2) * SL.S) := by
            rw [vcp, hac, hΔ]; ring
          rw [e]
          have t := (abs_add_le _ ((φ.hp : ℝ) - κ * (π / 2) * SL.S)).trans (add_le_add_left (abs_add_le
            (((valW (subW φ.H D) : ℤ) : ℝ) - (φ.hp - ds)) Δ) _)
          rw [abs_sub_comm (φ.hp : ℝ) (κ * (π / 2) * SL.S)] at t
          push_cast
          rw [natAbs_cast]; push_cast
          linarith only [t, hΔ0, hhp]
        · rw [abs_of_nonneg hge, p0, pow_zero, mul_one, hac]; push_cast
          have := mul_nonneg hA0 hS.le
          linarith only [this, p1]
        · rw [abs_of_nonneg hge, p0, pow_zero, mul_one, hac]
          by_cases ht : φ.eh + Hi ≤ φ.hp
          · rw [Nat.cast_sub ht]; push_cast; linarith only [hr.2, p2]
          · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, ← hac]; exact mul_nonneg hge hS.le
    · -- `arccos x`, `x < 0`
      have ed := hd.2 rfl
      rw [ed] at fd vd
      obtain ⟨fcn, vcn⟩ := subW_valM m fH fd hφ.H2 (by rw [vd, neg_one_mul, abs_neg]; exact hD4) hcn
        (by rw [hex2, Int.cast_add, vH, vD, vd]; ring)
      rw [← ed] at fcn vcn
      have hac : κ * arccos (-1 * a) = κ * (π / 2) + κ * arcsin a := by
        rw [Real.arccos, hsin]; ring
      refine lastOK_spec m h2 hc G0 hp fcn ?_ ?_ ?_
      · rw [p0, pow_zero, mul_one, abs_mulS]
        have e : (val (ExecFloat.Binary.sub (SL.word φ.H) d m) + -1 * R * q - κ * arccos (-1 * a)) * SL.S =
            (((valW (subW φ.H (D + 2 ^ 63)) : ℤ) : ℝ) - (φ.hp + ds)) + -Δ + (φ.hp - κ * (π / 2) * SL.S) := by
          rw [vcn, hac, hΔ]; ring
        rw [e]
        have t := (abs_add_le _ ((φ.hp : ℝ) - κ * (π / 2) * SL.S)).trans (add_le_add_left (abs_add_le
          (((valW (subW φ.H (D + 2 ^ 63)) : ℤ) : ℝ) - (φ.hp + ds)) (-Δ)) _)
        rw [abs_sub_comm (φ.hp : ℝ) (κ * (π / 2) * SL.S), abs_neg] at t
        push_cast
        rw [natAbs_cast]; push_cast
        linarith only [t, hΔ0, hhp]
      · rw [abs_of_nonneg hge, p0, pow_zero, mul_one, hac]; push_cast
        linarith only [hr.2, p1]
      · rw [abs_of_nonneg hge, p0, pow_zero, mul_one, hac]
        by_cases ht : φ.eh ≤ φ.hp + Lo
        · rw [Nat.cast_sub ht]; push_cast; linarith only [hr.1, p2]
        · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, ← hac]; exact mul_nonneg hge hS.le

end Mathri.Atan.ArcRow
