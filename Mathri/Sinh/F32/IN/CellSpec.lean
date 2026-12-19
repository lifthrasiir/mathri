/-
`sinhf_in`, `coshf_in` and `tanhf_in` on the CellPoly kernels keep their promises in every
rounding mode (`hcpInSinhFn_spec`, `hcpInCoshFn_spec`, `hcpInTanhFn_spec`), under the axioms of
the `_cr` programs (`Mathri.TMD.sinhf_cell`, `coshf_cell`, `tanhf_cell`) and the checks of
`HCPOK`, with the listed inputs `Ein` (`hcpExcOK`, `hcpCover`, `hcpEvSame`):

* `2^-12 ≤ |x|` below the limit: the kernel path (`hcp_main_in`);
* `|x| < 2^-12`: the integer tiny paths (`Mathri.F32.tinyAbove_enclX`, `tinyBelow_enclX`; `cosh`:
  `[1, 1⁺]`, `[1, 1]` at `±0`);
* past the limit: `[largest finite, +∞]` for `|sinh x|, cosh x ≥ 2^128`, `[1⁻, 1]` for
  `tanh |x| ∈ [1 - 2^-27, 1)`, negated and swapped for `x < 0`.
-/
module

public import Mathri.Sinh.F32.IN.CellMain
public import Mathri.Sinh.F32.CR.CellPoly.Spec
public import Mathri.Sinh.Spec
public import Mathri.F32.InTiny
import Mathri.Real.HypTiny
import Mathri.Real.Sinh
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Interval
import Mathri.F32.InShellSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW endsW_eq word32_toNat word32_lit word_and_abs encl_max encl_neg
  tinyBelowF tinyAboveF tinyBelow_enclX tinyAbove_enclX)

set_option exponentiation.threshold 2000

/-! ## The ends past the kernel (as in the earlier `Mathri.Sinh.F32.IN.Spec`) -/

private theorem enclX_open' {lo hi : Binary32} {v : ℝ} (fl : F32.Fin32 lo) (fh : F32.Fin32 hi)
    (h1 : F32.val lo < v) (h2 : v < F32.val hi)
    (hgap : ∀ z : Binary32, F32.Fin32 z → F32.val lo < F32.val z → F32.val hi ≤ F32.val z)
    (hl0 : F32.val lo ≠ 0) (hh0 : F32.val hi ≠ 0) : F32.EnclX lo hi v := by
  refine F32.enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z hz hlo hhi => ?_⟩
    (fun z hz e => ?_) (fun _ _ e => absurd e hl0) (fun _ _ e => absurd e hh0)
  · rcases hlo with hlo | ⟨-, hlo⟩
    · exact absurd (hlo ▸ fl) (by decide)
    rcases hhi with hhi | ⟨-, hhi⟩
    · exact absurd (hhi ▸ fh) (by decide)
    have := hgap z hz hlo; linarith only [this, hhi]
  · have := hgap z hz (e ▸ h1); linarith only [this, e, h2]

private theorem enclX_big' {f : ℝ} (h : 2 ^ 128 ≤ f) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hE := encl_max (f := f) (by rw [hMv]; push_cast; linarith only [h])
  refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h]))
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_pos (by positivity)] at this
    have : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith
  · rw [hMv] at e; norm_num at e

private theorem enclX_nbig' {f : ℝ} (h : f ≤ -2 ^ 128) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0xff800000) (ExecFloat.Binary.ofNatBits 0xff7fffff) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -((2 ^ 24 - 1) * 2 ^ 104))
    (by decide +kernel)
  have hE := encl_neg (encl_max (f := -f) (by
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [v]; push_cast; linarith only [h]))
  rw [neg_neg, show -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff800000 by decide,
    show -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff7fffff by decide] at hE
  refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by
    have : (0 : ℝ) < 2 ^ 128 := by positivity
    linarith only [this, h])) (fun _ _ e => ?_)
  · have := F32.abs_val_le_max hz
    rw [F32.maxR, F32.posMax_eq, e, abs_of_neg (by
      have : (0 : ℝ) < 2 ^ 128 := by positivity
      linarith only [this, h])] at this
    have : (16777215 : ℝ) * 2 ^ (104 : ℤ) < 2 ^ 128 := by norm_num
    linarith
  · rw [hMv] at e; norm_num at e

private theorem coshTiny_enclX' {x : Binary32} (hx : F32.Fin32 x) (ht : |F32.val x| < 1 / 4096) :
    F32.EnclX (hcpInTinyF .cosh (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (hcpInTinyF .cosh (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1
      (Real.cosh (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨-, -, s3, s4⟩ := F32.val_word_sign x hx
  obtain ⟨o1, o2⟩ := F32.one32_spec
  simp only [hcpInTinyF]
  rw [word_and_abs _ hw]
  by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
  · simp only [hz, show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq]
    show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) _
    rw [s4 hz, Real.cosh_zero, ← o2]
    exact F32.enclX_self o1
  have hz' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (1#32).toNat := by
    rw [show (1#32).toNat = 1 from rfl]; omega
  simp only [hz', ite_false, endsW_eq]
  show F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800001) _
  obtain ⟨c1, c2⟩ := Mathri.Real.cosh_tiny (s3 hz) ht
  obtain ⟨n1, n2⟩ := F32.of_decodes (w := 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by decide +kernel)
  have hN := F32.next_spec o1 (by rw [o2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  refine enclX_open' o1 n1 (by rw [o2]; exact c1) (by rw [n2]; push_cast; exact c2)
    (fun z hz hzl => (hN.2 z hz hzl).2) (by rw [o2]; norm_num) (by rw [n2]; norm_num)

private theorem tanhBig_enclX' {t : ℝ} (h : 10 ≤ t) :
    F32.EnclX (ExecFloat.Binary.ofNatBits 0x3f7fffff) (ExecFloat.Binary.ofNatBits 0x3f800000)
      (Real.tanh t) ∧
    F32.EnclX (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0xbf7fffff)
      (Real.tanh (-t)) := by
  obtain ⟨g1, g2⟩ := Mathri.Real.tanh_ge_ten h
  obtain ⟨o1, o2⟩ := F32.one32_spec
  obtain ⟨m1, m2⟩ := F32.mone32_spec
  obtain ⟨p1, p2⟩ := F32.of_decodes (w := 0x3f7fffff) (q := 1 - 1 / 2 ^ 24) (by decide +kernel)
  obtain ⟨q1, q2⟩ := F32.of_decodes (w := 0xbf7fffff) (q := -(1 - 1 / 2 ^ 24))
    (by decide +kernel)
  have hP := F32.prev_spec (.inl ⟨o1, by rw [o2]; norm_num⟩)
  rw [word32_lit _ (by norm_num)] at hP
  have hN := F32.next_neg m1 (by rw [m2]; norm_num)
  rw [word32_lit _ (by norm_num)] at hN
  have e27 : (1 : ℝ) - 1 / 2 ^ 24 < 1 - 1 / 2 ^ 27 := by norm_num
  constructor
  · refine enclX_open' p1 o1 (by rw [p2]; push_cast; linarith only [e27, g1]) (by rw [o2]; exact g2)
      (fun z hz hzl => ?_) (by rw [p2]; norm_num) (by rw [o2]; norm_num)
    by_contra hc
    have := hP.2.2.2 z hz (.inr (not_le.1 hc))
    linarith only [this, hzl]
  · rw [Real.tanh_neg]
    have hq : F32.val (ExecFloat.Binary.ofNatBits 0xbf7fffff : Binary32) = -(1 - 1 / 2 ^ 24) := by
      rw [q2]; push_cast; ring
    refine enclX_open' m1 q1 (by rw [m2]; linarith only [g2]) (by rw [hq]; linarith only [e27, g1])
      (fun z hz hzl => hN.2.2 z hz hzl) (by rw [m2]; norm_num) (by rw [q2]; norm_num)

private theorem word_hi {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : F32.wordAbs32 c ≤ |F32.val x| := by
  have hcm := F32.word_cmp32 hx hc
  rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
  · exact (hcm.2.2 h').le
  · exact (hcm.2.1 (by omega)).ge

/-- The odd big ends: `[lo, hi]` for `x > 0`, negated and swapped for `x < 0`. -/
private theorem sgnBig_enclX {x : Binary32} (hx : F32.Fin32 x) {lo hi inf : BitVec 32} {F : ℝ → ℝ}
    (hodd : ∀ t, F (-t) = -F t)
    (hp : 0 ≤ F32.val x → F32.EnclX (ExecFloat.Binary.ofNatBits lo.toNat)
      (ExecFloat.Binary.ofNatBits hi.toNat) (F (F32.val x)))
    (hn : F32.val x ≤ 0 → F32.EnclX (ExecFloat.Binary.ofNatBits (hi ^^^ 0x80000000#32).toNat)
      (ExecFloat.Binary.ofNatBits (lo ^^^ 0x80000000#32).toNat) (F (F32.val x))) :
    F32.EnclX (hcpInSgnBigF lo hi inf (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
      (hcpInSgnBigF lo hi inf (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1
      (F (F32.val x)) := by
  have _ := hodd
  unfold hcpInSgnBigF
  rw [ite_eq_left (F32.fin_ax hx), F32.wordOf_toNat]
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  by_cases hs : ExecFloat.Binary.toNatBits x < (0x80000000#32).toNat
  · rw [ite_eq_left hs, endsW_eq]; exact hp (s1 hs)
  · rw [ite_eq_right hs, endsW_eq]; exact hn (s2 (Nat.le_of_not_lt hs))

private theorem tiny_zero' {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 = x ∧
    (tinyBelowF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 = x ∧
    (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1 = x ∧
    (tinyAboveF (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.1 = x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
  unfold tinyBelowF tinyAboveF
  rw [word_and_abs _ hw, hz]
  simp only [show (0 : ℕ) < (1#32).toNat from by decide, ite_true, endsW_eq, word32_toNat,
    ExecFloat.Binary.ofNatBits_toNatBits, and_self]

/-! ## Every finite input -/

/-- **The strict enclosure of `F(x)`** on every finite input, in every mode. -/
theorem hcpInF_enclX {W : HCPWords} {kind : HKind} {c1 c2 c3 c4 c5 c6 : ℚ}
    {E near Ein : List (ℕ × ℕ)} {ev : List (ℕ × List (ℕ × ℕ))}
    (h : HCPOK W kind c1 c2 c3 c4 c5 c6 E near ev) (hexc : hcpExcOK kind Ein near = true)
    (hcov : hcpCover near (ev.map Prod.fst ++ Ein.map Prod.fst) = true) (hs : hcpEvSame Ein ev = true)
    (hax : Mathri.TMD.HypCell (hcpFunR kind) 0x39800000 (hcpLim kind) near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.EnclX (hcpInF m W kind Ein x).1 (hcpInF m W kind Ein x).2.1 (hcpFunR kind (F32.val x)) := by
  have hax' := F32.ax_toNat x
  have hlim : (BitVec.ofNat 32 (hcpLim kind)).toNat = hcpLim kind := by cases kind <;> rfl
  have htiny : (BitVec.ofNat 32 wHTiny).toNat = 0x39800000 := rfl
  unfold hcpInF
  dsimp only
  rw [hax', hlim, htiny]
  by_cases hst : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left hst]
    have h1 : |F32.val x| < 1 / 4096 := by
      have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
      have hw : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
      rw [hw] at hc
      exact hc.1 hst
    cases kind
    · exact tinyAbove_enclX Real.sinh_neg (fun t h0 h1 => Mathri.Real.sinh_tiny h0 h1) hx h1
    · exact coshTiny_enclX' hx h1
    · exact tinyBelow_enclX Real.tanh_neg (fun t h0 h1 => Mathri.Real.tanh_tiny_pos h0 h1) hx h1
  · rw [ite_eq_right hst]
    by_cases hk : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hcpLim kind
    · rw [ite_eq_left hk]
      exact hcp_main_in h hexc hcov hs hax m hx (by omega) hk
    · rw [ite_eq_right hk]
      cases kind
      · have hb := (hcp_ovf (hcp_big_word hx hk)).1
        refine sgnBig_enclX hx Real.sinh_neg (fun hp => ?_) (fun hn => ?_)
        · rw [abs_of_nonneg hp] at hb; exact enclX_big' hb
        · rw [abs_of_nonpos hn, Real.sinh_neg] at hb
          exact enclX_nbig' (show Real.sinh (F32.val x) ≤ -2 ^ 128 by linarith only [hb])
      · have hb := (hcp_ovf (hcp_big_word hx hk)).2
        rw [Real.cosh_abs] at hb
        show F32.EnclX (hcpInEvenBigF _).1 (hcpInEvenBigF _).2.1 _
        unfold hcpInEvenBigF
        rw [ite_eq_left (F32.fin_ax hx), endsW_eq]
        exact enclX_big' hb
      · have hge : 10 ≤ |F32.val x| := by
          have := word_hi hx (c := 0x41200000) (by norm_num) hk
          have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
          rwa [hw] at this
        obtain ⟨e1, e2⟩ := tanhBig_enclX' hge
        refine sgnBig_enclX hx Real.tanh_neg (fun hp => ?_) (fun hn => ?_)
        · rw [abs_of_nonneg hp] at e1; exact e1
        · rw [abs_of_nonpos hn, neg_neg] at e2; exact e2

/-! ## The programs -/

private theorem nan_words {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 ∧
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) ≠ 0x7f800000#32 := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  refine ⟨by omega, fun h => ?_⟩
  have := congrArg BitVec.toNat h
  rw [F32.ax_toNat] at this
  rw [this] at hn
  exact absurd hn (by decide)

/-- NaN gives `[NaN, NaN]`. -/
theorem hcpInF_nan (m : Mode) (W : HCPWords) (kind : HKind) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (hcpInF m W kind E x).1 = true ∧
      ExecFloat.Binary.isNaN (hcpInF m W kind E x).2.1 = true := by
  obtain ⟨h1, h2⟩ := nan_words hx
  have hlim : (BitVec.ofNat 32 (hcpLim kind)).toNat = hcpLim kind := by cases kind <;> rfl
  have hl : hcpLim kind ≤ 0x7f800000 := by cases kind <;> decide
  unfold hcpInF
  dsimp only
  rw [F32.ax_toNat, hlim, show (BitVec.ofNat 32 wHTiny).toNat = 0x39800000 from rfl,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  cases kind <;>
  · simp only [hcpInBigF, hcpInSgnBigF, hcpInEvenBigF]
    rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right h1,
      ite_eq_right h2]
    decide

theorem hcpInSinhFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .sinh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.sinh 0x39800000 0x42b2d4fd near)
    (hexc : hcpExcOK .sinh Ein near = true)
    (hcov : hcpCover near (ev.map Prod.fst ++ Ein.map Prod.fst) = true) (hs : hcpEvSame Ein ev = true)
    {H : ExHash} (hH : Ein = [] ∨ cpHashOK H Ein = true) (name : String) (m : Mode) :
    SinhSpec32In ((hcpInFn W .sinh Ein H name).runM m) := by
  have hrun := hcpInFn_runM m W .sinh hH name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact hcpInF_enclX h hexc hcov hs hax m hx
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInSgnBigF
    simp +decide only [F32.inf32, ite_true, ite_false, endsW]
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInSgnBigF
    simp +decide only [F32.ninf32, ite_true, ite_false, endsW]
  · rw [hrun]; exact hcpInF_nan m W .sinh Ein hx
  · have hz := tiny_zero' hx h0
    have hw := F32.bits32_lt x
    have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
    rw [hrun]; unfold hcpInF; dsimp only
    rw [F32.ax_toNat, hz', ite_eq_left (by decide)]
    simp only [hcpInTinyF, hz.2.2.1, hz.2.2.2]

theorem hcpInCoshFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .cosh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.cosh 0x39800000 0x42b2d4fd near)
    (hexc : hcpExcOK .cosh Ein near = true)
    (hcov : hcpCover near (ev.map Prod.fst ++ Ein.map Prod.fst) = true) (hs : hcpEvSame Ein ev = true)
    {H : ExHash} (hH : Ein = [] ∨ cpHashOK H Ein = true) (name : String) (m : Mode) :
    CoshSpec32In ((hcpInFn W .cosh Ein H name).runM m) := by
  have hrun := hcpInFn_runM m W .cosh hH name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hrun]; exact hcpInF_enclX h hexc hcov hs hax m hx
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInEvenBigF
    simp +decide only [F32.inf32, ite_true, ite_false, endsW]
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInEvenBigF
    simp +decide only [F32.ninf32, F32.inf32, ite_true, ite_false, endsW]
  · rw [hrun]; exact hcpInF_nan m W .cosh Ein hx

theorem hcpInTanhFn_spec {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} {E near Ein : List (ℕ × ℕ)}
    {ev : List (ℕ × List (ℕ × ℕ))} (h : HCPOK W .tanh c1 c2 c3 c4 c5 c6 E near ev)
    (hax : Mathri.TMD.HypCell Real.tanh 0x39800000 0x41200000 near)
    (hexc : hcpExcOK .tanh Ein near = true)
    (hcov : hcpCover near (ev.map Prod.fst ++ Ein.map Prod.fst) = true) (hs : hcpEvSame Ein ev = true)
    {H : ExHash} (hH : Ein = [] ∨ cpHashOK H Ein = true) (name : String) (m : Mode) :
    TanhSpec32In ((hcpInFn W .tanh Ein H name).runM m) := by
  have hrun := hcpInFn_runM m W .tanh hH name
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hrun]; exact hcpInF_enclX h hexc hcov hs hax m hx
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInSgnBigF
    simp +decide only [F32.inf32, one32, ite_true, ite_false, endsW]
  · rw [hrun]; unfold hcpInF hcpInBigF hcpInSgnBigF
    simp +decide only [F32.ninf32, none32, ite_true, ite_false, endsW]
  · rw [hrun]; exact hcpInF_nan m W .tanh Ein hx
  · have hz := tiny_zero' hx h0
    have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
      by_contra c; exact (F32.val_word_sign x hx).2.2.1 c h0
    rw [hrun]; unfold hcpInF; dsimp only
    rw [F32.ax_toNat, hz', ite_eq_left (by decide)]
    simp only [hcpInTinyF, hz.1, hz.2.1]

end Mathri.Sinh
