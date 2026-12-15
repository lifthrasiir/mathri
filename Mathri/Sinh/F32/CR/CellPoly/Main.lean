/-
The kernel path of the CellPoly `sinhf`, `coshf` and `tanhf`: for `2^-12 ≤ |x|` below the limit
(`hcpLim`), the exceptions around the rounded kernel give the rounding of `F(x)` in the mode `m`
(`hcp_main`), from the axiom `Mathri.TMD.<f>f_cell` and the checks of `HCPOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `13·2^-52·|F(x)|` of `F(x)` (`hcpSinhKer`, `hcpCoshKer`, `hcpTanhKer`), so in the cell of
  `|F(x)|` widened by `2^-48·|F(x)|`;
* the listed inputs of either sign are exceptions whose binary64 lies in the cell (`hcpExcOK`),
  or have their kernel result evaluated in each mode (`hcpEvalOK`, `hcpEvalRun`).

A binary64 of the sign of `F(x)` whose magnitude lies in the cell of `|F(x)|` rounds like `F(x)` in
every mode (`Mathri.F32.isRound_of_cell_signed`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Check
public import Mathri.Sinh.F32.CR.CellPoly.KerSpec
public import Mathri.Sinh.F32.CR.CellPoly.TMD
public import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The function of each kind. -/
noncomputable def hcpFunR : HKind → ℝ → ℝ
  | .sinh => Real.sinh
  | .cosh => Real.cosh
  | .tanh => Real.tanh

/-- The checks of one instance, beside the axiom. -/
structure HCPOK (W : HCPWords) (kind : HKind) (c1 c2 c3 c4 c5 c6 : ℚ) (E near : List (ℕ × ℕ))
    (ev : List (ℕ × List (ℕ × ℕ))) : Prop where
  coeffs : HCoeffs W c1 c2 c3 c4 c5 c6
  poly : HPolyOK c1 c2 c3 c4 c5 c6
  tab : hcpTabOK W.M = true
  excOK : hcpExcOK kind E near = true
  evalOK : hcpEvalOK kind near ev = true
  cover : hcpCover near (ev.map Prod.fst ++ E.map Prod.fst) = true
  run : ∀ m : Mode, hcpEvalRun m W kind ev = true

/-! ## The real functions -/

theorem hcpFunR_pos (kind : HKind) {t : ℝ} (ht : 0 < t) : 0 < hcpFunR kind t := by
  cases kind
  · exact Real.sinh_pos_iff.2 ht
  · exact Real.cosh_pos t
  · show 0 < Real.tanh t
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)

theorem hcpFunR_neg (kind : HKind) (t : ℝ) :
    hcpFunR kind (-t) = if kind.odd then -hcpFunR kind t else hcpFunR kind t := by
  cases kind
  · exact Real.sinh_neg t
  · exact Real.cosh_neg t
  · exact Real.tanh_neg t

/-- `F(x)` from `F(|x|)`: `|F(x)| = F(|x|)`, with the sign of `x` for odd `F`. -/
theorem hcpFunR_abs (kind : HKind) {t : ℝ} (ht : t ≠ 0) :
    |hcpFunR kind t| = hcpFunR kind |t| ∧ (hcpFunR kind t < 0 ↔ kind.odd = true ∧ t < 0) := by
  have hp := hcpFunR_pos kind (abs_pos.2 ht)
  rcases lt_or_gt_of_ne ht with h | h
  · have e : hcpFunR kind t = if kind.odd then -hcpFunR kind |t| else hcpFunR kind |t| := by
      have e0 : t = -|t| := by rw [abs_of_neg h]; ring
      conv_lhs => rw [e0]
      exact hcpFunR_neg kind |t|
    rw [e]
    have hn : t < 0 := h
    cases ho : kind.odd
    · simp only [Bool.false_eq_true, ite_false, false_and, iff_false, not_lt]
      exact ⟨abs_of_pos hp, hp.le⟩
    · simp only [ite_true, true_and, abs_neg]
      refine ⟨abs_of_pos hp, ?_, ?_⟩
      · intro _; exact hn
      · intro _; linarith only [hp]
  · rw [abs_of_pos h]
    have := hcpFunR_pos kind h
    refine ⟨abs_of_pos this, ?_, ?_⟩
    · intro h'; linarith only [this, h']
    · rintro ⟨-, h'⟩; linarith only [h, h']

/-! ## The kernel's error -/

/-- The largest input of the kernel: `0x42b2d4fc` (sinh, cosh), below `10` (tanh). -/
noncomputable def hcpLimR : HKind → ℝ
  | .tanh => 10
  | _ => 11719932 / 131072

/-- The sign of the kernel's result. -/
def hcpSgnK (kind : HKind) (neg : Bool) : ℝ := if kind.odd then hcpSgn neg else 1

theorem hcpKer_err (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ}
    (hC : HCoeffs W c1 c2 c3 c4 c5 c6) (hP : HPolyOK c1 c2 c3 c4 c5 c6)
    (hT : hcpTabOK W.M = true) (kind : HKind) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a ≤ hcpLimR kind) (neg : Bool) :
    Fin64 (hcpCoreM m W kind neg (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) ∧
      |val (hcpCoreM m W kind neg (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2) -
          hcpSgnK kind neg * hcpFunR kind (F32.val a)| ≤
        13 / 2 ^ 52 * hcpFunR kind (F32.val a) := by
  cases kind
  · exact hcpSinhKer m hC hP hT ha h0 h1 neg
  · obtain ⟨f, e⟩ := hcpCoshKer m hC hP hT ha h0 h1 neg
    refine ⟨f, ?_⟩
    simp only [hcpSgnK, HKind.odd, Bool.false_eq_true, ite_false, one_mul, hcpFunR]
    have := Real.cosh_pos (F32.val a)
    linarith only [e, this]
  · exact hcpTanhKer m hC hP hT ha h0 h1 neg

/-- `F(|x|) ≤ 2^128 - 2^107` below the limit. -/
theorem hcpFunR_le (kind : HKind) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ hcpLimR kind) :
    hcpFunR kind t ≤ 2 ^ 128 - 2 ^ 107 := by
  have hc : Real.cosh t ≤ 2 ^ 128 - 2 ^ 107 := by
    have hl : t ≤ 11719932 / 131072 := by
      cases kind <;> simp only [hcpLimR] at h1 <;> linarith only [h1]
    have := Mathri.Real.exp_ovf_lo hl
    have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
    rw [Real.cosh_eq]; linarith only [this, h3]
  cases kind
  · exact (Real.sinh_lt_cosh t).le.trans hc
  · exact hc
  · show Real.tanh t ≤ _
    have := Real.tanh_lt_one t
    linarith only [this]

/-! ## The words -/

theorem hcp_word_lo {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : 1 / 2 ^ 12 ≤ |F32.val x| := by
  have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have hw : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
  rw [hw] at hc
  rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hc.2.2 h').le
  · exact (hc.2.1 (by omega)).ge

theorem hcp_word_hi (kind : HKind) {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim kind) : |F32.val x| ≤ hcpLimR kind := by
  cases kind
  case tanh =>
    have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
    have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
    rw [hw] at hc
    exact (hc.1 h).le
  all_goals
    have hc := F32.word_cmp32 hx (c := 0x42b2d4fc) (by norm_num)
    have hw : F32.wordAbs32 0x42b2d4fc = 11719932 / 131072 := by unfold F32.wordAbs32; norm_num
    rw [hw] at hc
    simp only [hcpLim] at h
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b2d4fc with h' | h'
    · exact (hc.1 h').le
    · exact (hc.2.1 (by omega)).le

/-- The model's kernel at the word of `x` is the kernel on `|x|`, with the sign of `x`. -/
private theorem hcpKerM_eq (m : Mode) (W : HCPWords) (kind : HKind) (x : Binary32) :
    hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      hcpCoreM m W kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
        (hcpRedM m kind (extM m (ExecFloat.Binary.abs x))).1
        (hcpRedM m kind (extM m (ExecFloat.Binary.abs x))).2 := by
  have hw := F32.bits32_lt x
  have e1 : (ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat) : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← F32.toNatBits_abs, ExecFloat.Binary.ofNatBits_toNatBits]
  have e2 : decide ((0x7fffffff#32).toNat < (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat) =
      decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
    have e3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
      F32.wordOf_toNat x
    have e4 : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
    rw [e3, e4]
    simp only [decide_eq_decide]
    omega
  unfold hcpKerM
  simp only [e1, e2]

/-! ## The kernel path -/

/-- The kernel's result (or that of an exception) rounds as a binary64 `z` of the sign of `F(x)`
in the cell of `|F(x)|`. -/
private theorem hcp_round_z (m : Mode) (kind : HKind) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0) {n : ℕ}
    (hv1 : F32.g25 n < hcpFunR kind |F32.val x|) (hv2 : hcpFunR kind |F32.val x| < F32.g25 (n + 1))
    {z : Binary64} (hz : hcpInCellS (hcpNegW kind (ExecFloat.Binary.toNatBits x)) n z = true) :
    F32.IsRound m (hcpFunR kind (F32.val x)) (rndM m z) := by
  obtain ⟨zf, z0, zs, z1, z2, zmax⟩ := hcpInCellS_spec hz
  obtain ⟨habs, hsg⟩ := hcpFunR_abs kind hx0
  have hxs : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    obtain ⟨s1, s2, s3, -⟩ := F32.val_word_sign x hx
    constructor
    · intro h; by_contra hc; have := s1 (by omega); linarith only [this, h]
    · intro h; exact lt_of_le_of_ne (s2 h) hx0
  refine F32.isRound_of_cell_signed m n zf z0 ?_ zmax z1 z2 (by rw [habs]; exact hv1)
    (by rw [habs]; exact hv2)
  rw [zs, hsg, hxs, hcpNegW, Bool.and_eq_true, decide_eq_true_eq]

/-- **The kernel path**: for `2^-12 ≤ |x|` below the limit, the exceptions around the rounded
kernel give the rounding of `F(x)` in `m`. -/
theorem hcp_main {W : HCPWords} {kind : HKind} {c1 c2 c3 c4 c5 c6 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W kind c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell (hcpFunR kind) 0x39800000 (hcpLim kind) near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hhi : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim kind) :
    F32.IsRound m (hcpFunR kind (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))) := by
  have hw := F32.bits32_lt x
  set a := ExecFloat.Binary.abs x with hadef
  have haf : F32.Fin32 a := F32.abs_fin hx
  have hav : F32.val a = |F32.val x| := F32.val_abs hx
  have hab : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.toNatBits_abs32 x
  have hA0 := hcp_word_lo hx hlo
  have hA1 := hcp_word_hi kind hx hhi
  have hx0 : F32.val x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hA0; linarith only [hA0]
  have hax' := hax a (by rw [hab]; exact hlo) (by rw [hab]; exact hhi)
  rw [hav, hab] at hax'
  have hFp := hcpFunR_pos kind (abs_pos.2 hx0)
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (rndM m (hcpKerM m W kind (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      rw [hl] at hax'
      obtain ⟨n, c1', c2'⟩ := hax'
      rw [hcpKerM_eq]
      obtain ⟨yf, ye⟩ := hcpKer_err m h.coeffs h.poly h.tab kind haf (by rw [hav]; exact hA0)
        (by rw [hav]; exact hA1) (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
      rw [hav] at ye
      set y := hcpCoreM m W kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
        (hcpRedM m kind (extM m a)).1 (hcpRedM m kind (extM m a)).2
      set Fa := hcpFunR kind |F32.val x|
      set s := hcpSgnK kind (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
      have hs : s = 1 ∨ s = -1 := by
        simp only [s, hcpSgnK]; split
        · exact hcpSgn_cases _
        · exact Or.inl rfl
      -- `|y|` within `13·2^-52·Fa` of `Fa`
      have hya : |(|val y| - Fa)| ≤ 13 / 2 ^ 52 * Fa := by
        rcases hs with hs | hs
        · rw [hs, one_mul] at ye
          have := abs_abs_sub_abs_le_abs_sub (val y) Fa
          rw [abs_of_pos hFp] at this
          exact this.trans ye
        · rw [hs, neg_one_mul] at ye
          have := abs_abs_sub_abs_le_abs_sub (val y) (-Fa)
          rw [abs_neg, abs_of_pos hFp] at this
          exact this.trans ye
      have hya' := abs_le.1 hya
      have hb : 13 / 2 ^ 52 * Fa < 1 / 2 ^ 48 * Fa := mul_lt_mul_of_pos_right (by norm_num) hFp
      have hy0 : 0 < |val y| := by linarith only [hya'.1, hb, hFp, c1', g25_nonneg n]
      have hyne : val y ≠ 0 := abs_pos.1 hy0
      -- the sign of `y` is that of `F(x)`
      have hsy : val y < 0 ↔ hcpFunR kind (F32.val x) < 0 := by
        obtain ⟨habs, hsg⟩ := hcpFunR_abs kind hx0
        have hxs : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
          obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
          constructor
          · intro h; by_contra hc; have := s1 (by omega); linarith only [this, h]
          · intro h; exact lt_of_le_of_ne (s2 h) hx0
        have hye := abs_le.1 ye
        have hsF : s = -1 ↔ hcpFunR kind (F32.val x) < 0 := by
          rw [hsg, hxs]
          simp only [s, hcpSgnK]
          by_cases hw' : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x <;> cases kind.odd <;>
            simp [hcpSgn] <;> norm_num
        rw [← hsF]
        rcases hs with hs | hs
        · rw [hs] at hye ⊢
          constructor
          · intro h1; linarith only [hye.1, h1, hb, hFp]
          · intro h1; norm_num at h1
        · rw [hs] at hye ⊢
          constructor
          · intro _; rfl
          · intro _; linarith only [hye.2, hb, hFp]
      have hmax : |val y| ≤ F32.maxR := by
        have hle := hcpFunR_le kind (abs_nonneg _) hA1
        rw [F32.maxR, F32.posMax_eq]
        have : 13 / 2 ^ 52 * Fa ≤ 13 / 2 ^ 52 * (2 ^ 128 - 2 ^ 107) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
        linarith only [hya'.2, hle, this]
      obtain ⟨habs, -⟩ := hcpFunR_abs kind hx0
      exact F32.isRound_of_cell_signed m n yf hyne (by rw [hsy]) hmax
        (by linarith only [hya'.1, c1', hb]) (by linarith only [hya'.2, c2', hb])
        (by rw [habs]; linarith only [c1', hFp, hb])
        (by rw [habs]; linarith only [c2', show (0 : ℝ) < 1 / 2 ^ 48 * Fa by positivity])
    | some n =>
      rw [hl] at hax'
      obtain ⟨hv1, hv2⟩ := hax'
      obtain ⟨-, hk1, hk2⟩ := hcpCover_spec h.cover hl
      -- the word of `x` is evaluated: it is no exception
      have hmem : ExecFloat.Binary.toNatBits x ∈ ev.map Prod.fst ++ E.map Prod.fst := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
        · rwa [Nat.mod_eq_of_lt h'] at hk1
        · have : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 := by
            omega
          rwa [← this] at hk2
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        obtain ⟨-, n', z', hl', hrz, hz⟩ := hcpEval_spec h.evalOK (h.run m) hp
        rw [hp1] at hl' hrz hz
        rw [hl] at hl'
        cases hl'
        rw [hrz]
        exact hcp_round_z m kind hx hx0 hv1 hv2 hz
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact absurd (by rw [hp1]) (hnone p hp)
  · rw [hres]
    obtain ⟨hp32, n, hl, hz⟩ := hcpExcOK_spec h.excOK hpE
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32]
        at this
    rw [← hpx] at hl hz
    rw [hl] at hax'
    exact hcp_round_z m kind hx hx0 hax'.1 hax'.2 hz

end Mathri.Sinh
