/-
The binary64 `erf_p4` programs (`Mathri.Erf.e64QFn`, with FMA or without) on the words of
`Mathri.Erf.F64.P4.Data`: within `2^4` ulp of `erf x` on every finite input, in every rounding mode
(the same program), and the ends.

On `|x| < 2^-30` the integer path, on `[2^-30, 1/16)` the small path of `erf_p0` with `s + l`
rounded in the mode, on `[1/16, 95/16)` the cells (`Mathri.Erf.ECellQ.ok_spec`, error at most `2^-49`
relative), above `±1`.
-/
module

public import Mathri.Erf.F64.P4.Fn
public import Mathri.Erf.F64.P4.Cert
public import Mathri.Erf.F64.Kernel
public import Mathri.Erf.Promise
public import Mathri.Promise.Alt64
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Erf.F64.P4.Data (cells words)

set_option exponentiation.threshold 2000

private theorem fin_zero64 : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := val_ofNatBits_grid false 0 0 (by norm_num) (by norm_num) (Or.inl rfl)
  simpa using h

private theorem map_tab_eq {T : List (List (BitVec 64))} {ws : List ℕ} {i : BitVec 32}
    (hT : T.length = 9) (hw : ws.length = 9)
    (h : ∀ j, j < 9 → erfTab (T.getD j []) i = ws.getD j 0) :
    T.map (fun t => erfTab t i) = ws := by
  refine List.ext_getElem (by simp [hT, hw]) fun n h1 h2 => ?_
  simp only [List.length_map, hT] at h1
  have := h n h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < T.length),
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  simpa using this

private theorem ok_finC {e : ECellQ} (h : e.ok = true) : isFinW e.c = true := by
  simp only [ECellQ.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- The cell path on the word `A` of `|x|`, `1/16 ≤ |x| < 95/16`: the pair `(y, 0)`, `y` within
`2^-49` of `erf |x|`. -/
theorem e64QCell_spec (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fb0000000000000 ≤ A)
    (h2 : A < 0x4017c00000000000) :
    Fin64 (e64QCellM nf m words (BitVec.ofNat 64 A)).1 ∧
      Fin64 (e64QCellM nf m words (BitVec.ofNat 64 A)).2 ∧
      val (e64QCellM nf m words (BitVec.ofNat 64 A)).2 = 0 ∧
      |val (e64QCellM nf m words (BitVec.ofNat 64 A)).1 - erf (|val x|)| ≤
        e64QB * erf (|val x|) := by
  obtain ⟨hk1, hk94, hg, hz32, hz0⟩ := cell_split h1 h2
  generalize hkd : (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (1071 - A / 2 ^ 52) = k at hk1 hk94 hg hz32 hz0
  have hidx : e64Idx (BitVec.ofNat 64 A) = BitVec.ofNat 32 (k - 1 + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [e64Idx_toNat h1 (by omega), BitVec.toNat_ofNat, hkd]; omega
  generalize hed : cells.getD (k - 1) ⟨0, [], 0, 0, 0⟩ = e
  have hmem : k - 1 ∈ List.range 94 := List.mem_range.2 (by omega)
  have hok : e.ok = true := hed ▸ List.all_eq_true.1 F64.P4.Cert.cells_ok _ hmem
  have htab := List.all_eq_true.1 F64.P4.Cert.tables _ hmem
  rw [hed] at htab
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htab
  obtain ⟨⟨⟨⟨htw, hwl⟩, hTl⟩, hC⟩, hdq⟩ := htab
  have htw' : ∀ j, j < 9 → erfTab (words.T.getD j []) (BitVec.ofNat 32 (k - 1 + 1)) =
      e.ws.getD j 0 :=
    fun j hj => of_decide_eq_true (List.all_eq_true.1 htw j (List.mem_range.2 hj))
  have hmap := map_tab_eq hTl hwl htw'
  -- `|x|` and the center
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx (by omega)
  have habsW : (absW x).toNat = A := by unfold absW; rw [word64_abs_toNat, hA]
  rw [habsW] at fa va
  rw [hA] at va hxa
  obtain ⟨fc, vc⟩ := of_decodes (decodes_dq (ok_finC hok))
  have hc : (dq e.c : ℝ) = (2 * (k : ℝ) + 1) / 32 := by
    rw [hdq]; push_cast
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [this]; ring
  have hzv : |val (d64 A) - val (f64w e.c)| ≤ 2 ^ (1023 : ℤ) := by
    rw [va, vc, hc]; refine hz32.trans ?_
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith
  obtain ⟨fz, vz⟩ := subM_exact (m := m) fa fc hzv (by rw [va, vc, hc]; exact hg)
  have hzr : val (sub64M m (d64 A) (f64w e.c)) = wordAbs A - (2 * (k : ℝ) + 1) / 32 := by
    rw [vz, va, vc, hc]
  have hp : e64QCellM nf m words (BitVec.ofNat 64 A) =
      (e64QEval (e64QHM nf) (maM nf) m (sub64M m (d64 A) (f64w e.c)) e.ws, f64w 0) := by
    have hA64 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
    unfold e64QCellM
    rw [hidx, hA64, hmap, hC]
  obtain ⟨r1, r2⟩ := ECellQ.ok_spec (e64QHM_err nf) (maM_err nf) hok m fz
    (by rw [hzr]; exact hz32)
  have harg : (dq e.c : ℝ) + val (sub64M m (d64 A) (f64w e.c)) = (|val x|) := by
    rw [hzr, hc, hxa]; ring
  rw [harg] at r2
  rw [hp]
  exact ⟨r1, fin_zero64.1, fin_zero64.2, r2⟩

/-- The rounding of a pair `(y, ±0)` is `y`, in any mode. -/
theorem finRN_zero (m : Mode) {y z : Binary64} (fy : Fin64 y) (fz : Fin64 z) (hz : val z = 0)
    (hy : |val y| ≤ 2) : Fin64 (finRN m y z) ∧ val (finRN m y z) = val y := by
  have hr : |val y + val z| ≤ 2 ^ (1023 : ℤ) := by
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [hz, add_zero]; exact hy.trans this
  have hg : OnGrid (val y + val z) := by rw [hz, add_zero]; exact onGrid_val fy
  obtain ⟨f, v⟩ := addM_exact m fy fz hr hg
  exact ⟨f, by unfold finRN; rw [v, hz, add_zero]⟩

/-- `2^-49` of a value is within `2^4` ulp. -/
theorem qb_ulp (v : ℝ) : (e64QB : ℝ) * |v| ≤ (2 : ℝ) ^ (4 : ℤ) * ulp v := by
  have h := ulp_ge v
  have e : (e64QB : ℝ) = 2 ^ (4 : ℤ) * 2 ^ (-53 : ℤ) := by unfold e64QB; push_cast; norm_num
  rw [e, mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem ulp_nn (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (by positivity) (abs_nonneg v)).trans (ulp_ge v)

private theorem up4 {a v : ℝ} (h : a ≤ ulp v) : a ≤ (2 : ℝ) ^ (4 : ℤ) * ulp v := by
  refine h.trans ?_
  have : (1 : ℝ) ≤ 2 ^ (4 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  exact le_mul_of_one_le_left (ulp_nn v) this

/-- The rounding in any mode of a pair `(s, l)` for `erf v`: within `2^4` ulp. -/
theorem finAny_ok (m : Mode) (v : ℝ) (p : Binary64 × Binary64)
    (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |erf v|) (h : PairOK v p) :
    Fin64 (finRN m p.1 p.2) ∧ |val (finRN m p.1 p.2) - erf v| ≤ (2 : ℝ) ^ (4 : ℤ) * ulp (erf v) := by
  obtain ⟨f1, f2, e3, e4, -, e6⟩ := h
  have hr : |val p.1 + val p.2| ≤ 2 ^ (1023 : ℤ) := by
    have : |val p.1 + val p.2| ≤ |val p.1| + |val p.2| := abs_add_le _ _
    have h1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1022 : ℤ) / 2 := by
      rw [show (2 : ℝ) ^ (1022 : ℤ) / 2 = 2 ^ (1021 : ℤ) by
        rw [show (1022 : ℤ) = 1021 + 1 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h1022 : (2 : ℝ) ^ (1022 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hp : (0 : ℝ) ≤ 2 ^ (1022 : ℤ) := by positivity
    linarith only [this, e4, e6, h1000, h1022, hp]
  obtain ⟨f, herr⟩ := addM_err m f1 f2 hr
  refine ⟨f, ?_⟩
  have hB : (e64B : ℝ) = 1 / 2 ^ 54 - 1 / 2 ^ 60 := by unfold e64B; push_cast; ring
  rw [hB] at e3
  have hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
  have hη : η = 1 / 2 ^ 1075 := by unfold η; norm_num
  have hE := ulp_ge (erf v)
  have h53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [h53] at hE
  have hS : |val p.1 + val p.2| ≤ |erf v| + (1 / 2 ^ 54) * |erf v| := by
    have := abs_sub_abs_le_abs_sub (val p.1 + val p.2) (erf v)
    linarith only [this, e3, abs_nonneg (erf v)]
  have hη2 : 2 * η ≤ (1 / 2 ^ 70) * |erf v| := by
    have : (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 := by norm_num
    rw [this] at h0
    rw [hη]; linarith only [h0]
  have h4 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  have := abs_add_le (val (finRN m p.1 p.2) - (val p.1 + val p.2)) (val p.1 + val p.2 - erf v)
  have e : val (finRN m p.1 p.2) - erf v = (val (finRN m p.1 p.2) - (val p.1 + val p.2)) +
      (val p.1 + val p.2 - erf v) := by ring
  rw [e, h4]
  unfold finRN at this ⊢
  rw [hu] at herr
  linarith only [this, herr, e3, hS, hη2, hE, abs_nonneg (erf v)]

private theorem wa_small' : wordAbs wSmall64 = 1 / 16 := by unfold wordAbs wSmall64; norm_num
private theorem wa_tiny' : wordAbs wTiny64 = 2 ^ (-30 : ℤ) := by unfold wordAbs wTiny64; norm_num

/-- **The kernel** on `2^-30 ≤ |x| < 95/16`: its pair, rounded in any mode, within `2^4` ulp. -/
theorem e64QKer_spec (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) :
    Fin64 (finRN m (e64QKerM nf m words x).1 (e64QKerM nf m words x).2) ∧
      |val (finRN m (e64QKerM nf m words x).1 (e64QKerM nf m words x).2) - erf (val x)| ≤
        (2 : ℝ) ^ (4 : ℤ) * ulp (erf (val x)) := by
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hAd
  have hax : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A :=
    BitVec.eq_of_toNat_eq (by rw [word64_abs_toNat, BitVec.toNat_ofNat]; omega)
  have hx30 : (2 : ℝ) ^ (-30 : ℤ) ≤ |val x| := wa_tiny' ▸ word_ge hx (by unfold wTiny64; norm_num) h1
  have hAn : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have hker : e64QKerM nf m words x = if A < wSmall64 then e64SmallM m words x else
      (if ExecFloat.Binary.toNatBits x < 0x8000000000000000 then
        e64QCellM nf m words (BitVec.ofNat 64 A)
      else (-(e64QCellM nf m words (BitVec.ofNat 64 A)).1,
        -(e64QCellM nf m words (BitVec.ofNat 64 A)).2)) := by
    unfold e64QKerM e64KerG
    rw [hax]; dsimp only
    rw [hAn, sp64_bits]
  rw [hker]
  by_cases hs : A < wSmall64
  · rw [ite_eq_left hs]
    have hx16 : |val x| < 1 / 16 :=
      wa_small' ▸ (word_cmp hx (by unfold wSmall64; norm_num)).1 hs
    obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := small64_spec F64.Cert.small m hx hx30 hx16
    exact finAny_ok m (val x) _ (erf_abs_lb hx30) ⟨s1, s2, s3, s4, s5, s6⟩
  · rw [ite_eq_right hs]
    have hw := toNatBits_lt64 x
    have h16 : 0x3fb0000000000000 ≤ A := by unfold wSmall64 at hs; omega
    obtain ⟨c1, c2, c3, c4⟩ := e64QCell_spec nf m hx hAd.symm h16 h2
    have hpos := le_abs_of_word hx (T := 1019) (by norm_num) (by omega)
    generalize e64QCellM nf m words (BitVec.ofNat 64 A) = p at c1 c2 c3 c4
    have hy2 : |val p.1| ≤ 2 := by
      have he : erf (|val x|) ≤ 1 := (erf_lt_one (|val x|)).le
      have hz := erf_nonneg (abs_nonneg (val x))
      have hB : (e64QB : ℝ) ≤ 1 := by unfold e64QB; norm_num
      have := abs_sub_abs_le_abs_sub (val p.1) (erf (|val x|))
      rw [abs_of_nonneg hz] at this
      nlinarith only [this, c4, he, hz, hB]
    by_cases hsg : ExecFloat.Binary.toNatBits x < 0x8000000000000000
    · rw [ite_eq_left hsg]
      rw [abs_of_nonneg (hpos.2.1 hsg)] at c4
      obtain ⟨f, v⟩ := finRN_zero m c1 c2 c3 hy2
      refine ⟨f, ?_⟩
      rw [v]
      have hz := erf_nonneg (hpos.2.1 hsg)
      have := qb_ulp (erf (val x))
      rw [abs_of_nonneg hz] at this
      linarith only [c4, this]
    · rw [ite_eq_right hsg]
      have h0 : val x ≤ 0 := hpos.2.2 (by omega)
      rw [abs_of_nonpos h0] at c4
      obtain ⟨f, v⟩ := finRN_zero m (neg_fin c1) (neg_fin c2) (by rw [val_neg c2, c3, neg_zero])
        (by rw [val_neg c1, abs_neg]; exact hy2)
      refine ⟨f, ?_⟩
      rw [v, val_neg c1]
      have hz : erf (val x) ≤ 0 := by
        have := erf_nonneg (x := -val x) (by linarith)
        rw [erf_neg] at this; linarith
      have := qb_ulp (erf (val x))
      have hneg : erf (-val x) = -erf (val x) := erf_neg _
      rw [abs_of_nonpos hz] at this
      rw [hneg] at c4
      have e : -val p.1 - erf (val x) = -(val p.1 - -erf (val x)) := by ring
      rw [e, abs_neg]
      linarith only [c4, this, hneg]

/-- **Every finite input**, in any mode: within `2^4` ulp of `erf x`. -/
theorem e64QF_fin (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) :
    Fin64 (e64QF nf m words x) ∧
      |val (e64QF nf m words x) - erf (val x)| ≤ (2 : ℝ) ^ (4 : ℤ) * ulp (erf (val x)) := by
  have hlt := sp64_fin_lt hx
  unfold e64QF e64FG
  dsimp only
  rw [word64_abs_toNat, sp64_bits,
    ite_eq_left (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000)]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64
  · rw [ite_eq_left hb]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64
    · rw [ite_eq_left ht]
      obtain ⟨a, b⟩ := e64Tiny_spec hx ht
      exact ⟨a, up4 b⟩
    · rw [ite_eq_right ht]
      exact e64QKer_spec nf m hx ht hb
  · rw [ite_eq_right hb]
    obtain ⟨a, b⟩ := e64_big hx hb
    exact ⟨a, up4 b⟩

/-- **Round-to-nearest**: within `2^4` ulp of `erf x`, and the ends. -/
theorem e64Q_spec (nf : Bool) (name : String) : ErfSpec64 (e64QFn nf words name).run 4 := by
  have h : (e64QFn nf words name).run = e64QF nf .nearest words := by
    funext x; rw [← Fn1D.runM_nearest, e64QFn_runM]
  rw [h]
  exact ⟨fun x hx => e64QF_fin nf .nearest hx, e64FG_ends _ _ _⟩

private theorem alt_cond {x : Binary64} : alt64Cond 0x7ff0000000000000#64 x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show (0x7ff0000000000000#64 : BitVec 64).toNat = 0x7ff0000000000000 from rfl]
  have := toNatBits_lt64 x
  constructor
  · intro h; exact (fin_iff_word64 x).2 (by omega)
  · intro h; have := (fin_iff_word64 x).1 h; omega

/-- **Within `2^p` ulp in every mode of C**, as `Mathri.AltMode64`, for the program `f` of
round-to-nearest in it and the program `g` on every finite input in the others. -/
theorem erf_alt64_ofP {p : ℤ} {f g : Fn1D} (hf : ErfSpec64 f.run p)
    (hdir : ∀ m : Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    Fin64 x →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - erf (val x)| ≤ 2 ^ p * ulp (erf (val x)))
    (hends : ∀ m, ErfEnds64 (g.runM m)) (m : Mode) (hm : m.InC) :
    ErfSpec64 (f.runAlt64 g 0x7ff0000000000000#64 m) p := by
  obtain ⟨hf, hfends⟩ := hf
  by_cases hn : m = .nearest
  · have : f.runAlt64 g 0x7ff0000000000000#64 m = f.run := by
      funext x; unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => absurd hn h.1)]
    rw [this]; exact ⟨hf, hfends⟩
  have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
    rcases hm with h | h
    · exact absurd h hn
    · exact h
  have hfin : ∀ x, Fin64 x → f.runAlt64 g 0x7ff0000000000000#64 m x = g.runM m x :=
      fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_left ⟨hn, alt_cond.2 hx⟩]
  have hnf : ∀ x, ¬ Fin64 x → f.runAlt64 g 0x7ff0000000000000#64 m x = f.run x :=
      fun x hx => by
    unfold Fn1D.runAlt64; rw [ite_eq_right fun h => hx (alt_cond.1 h.2)]
  obtain ⟨-, -, -, hz⟩ := hends m
  obtain ⟨hnan, hinf, hninf, -⟩ := hfends
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hfin x hx]; exact hdir m hd x hx
  · rw [hnf x (sp64_nan_not_fin hx)]; exact hnan x hx
  · rw [hnf _ (by decide)]; exact hinf
  · rw [hnf _ (by decide)]; exact hninf
  · rw [hfin x hx]; exact hz x hx h0

/-- **Within `2^4` ulp in every mode of C**, as `Mathri.AltMode64`: the program of
round-to-nearest in it, and on every finite input the same program in the other modes. -/
theorem erfQ_alt64_spec (nf : Bool) (f g : String) (m : Mode) (hm : m.InC) :
    ErfSpec64 ((e64QFn nf words f).runAlt64 (e64QFn nf words g) 0x7ff0000000000000#64 m) 4 :=
  erf_alt64_ofP (e64Q_spec nf f)
    (fun m _ x hx => by rw [e64QFn_runM]; exact e64QF_fin nf m hx)
    (fun m => by
      rw [show (e64QFn nf words g).runM m = e64QF nf m words from funext (e64QFn_runM nf words g m)]
      exact e64FG_ends _ _ _) m hm

end Mathri.Erf
