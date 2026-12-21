/-
The interval ends of a binary64 `a` that lies in a cell of the 25-bit grid with `v`
(`Mathri.Tgamma.CellOK`), for `tgammaf_in`: `tail2FM m a` and `tail3FM m a` enclose `v` strictly in
every mode (`tail2_enclX_cellOK`, `tail3_enclX_cellOK`), the cells `0` and `1` (below `2^-149`,
where `Mathri.F32.tail2M_enclX_cell_signed` needs `2^-149 ≤ |v|`) included: there the ends are
`[+0, 2^-149]` or `[-2^-149, -0]` (`tail2_tiny_pos`, `tail2_tiny_neg`). Also `[c, c]` at a binary64
that is a binary32 (`tail3_enclX_exact`) and the ends at `±2^200` (`[M, +∞]`, `[-∞, -M]`).
-/
module

public import Mathri.Tgamma.F32.Cell
public import Mathri.F32.EndsSelEx
public import Mathri.Tgamma.F32.Fn
import Mathri.Tgamma.F32.Path
import Mathri.F32.CellIn
import Mathri.F32.Decode
import Mathri.F32.InMin
import Mathri.F32.InShellSpec
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.EndsX
import Mathri.F32.EndsEx

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.F32 (tail2FM tail3FM endsW EnclX maxR)

set_option exponentiation.threshold 2000

private theorem g1 : F32.g25 1 = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
private theorem g2 : F32.g25 2 = 2 ^ (-149 : ℤ) := by unfold F32.g25; norm_num

private theorem g_le {n : ℕ} (hn : n ≤ 1) : F32.g25 (n + 1) ≤ 2 ^ (-149 : ℤ) := by
  interval_cases n
  · rw [g1]; norm_num
  · rw [g2]

/-- A binary32 of magnitude at most `2^-149`: the magnitude word is `0` or `1`. -/
private theorem tiny_word {c : Binary32} (hc : F32.Fin32 c) (h : |F32.val c| ≤ 2 ^ (-149 : ℤ)) :
    ExecFloat.Binary.toNatBits c % 2 ^ 31 = 0 ∨ ExecFloat.Binary.toNatBits c % 2 ^ 31 = 1 := by
  by_cases hs : ExecFloat.Binary.toNatBits c % 2 ^ 31 < 2 ^ 23
  · rw [F32.abs_val_sub hs] at h
    have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have : ((ExecFloat.Binary.toNatBits c % 2 ^ 31 : ℕ) : ℝ) ≤ 1 := by
      by_contra h'; push Not at h'
      have := mul_lt_mul_of_pos_right h' hp
      linarith only [this, h]
    have : ExecFloat.Binary.toNatBits c % 2 ^ 31 ≤ 1 := by exact_mod_cast this
    omega
  · exfalso
    have := F32.abs_ge_word hc (k := 2 ^ 23) le_rfl (by omega)
    have e : ((2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) = 2 ^ (-126 : ℤ) := by norm_num
    have hl : (2 : ℝ) ^ (-149 : ℤ) < 2 ^ (-126 : ℤ) := by norm_num
    linarith only [this, e, hl, h]

/-- The binary32 `c = rnd(a)` of `a` in a cell below `2^-149`: its word. -/
private theorem tiny_c (m : Mode) {a : Binary64} {v : ℝ} {n : ℕ} (hn : n ≤ 1) (h : CellOK n a v) :
    F32.Fin32 (rndM m a) ∧
      (0 < val a → (ExecFloat.Binary.toNatBits (rndM m a) = 0 ∧ F32.val (rndM m a) = 0) ∨
        (ExecFloat.Binary.toNatBits (rndM m a) = 1 ∧ F32.val (rndM m a) = 2 ^ (-149 : ℤ))) ∧
      (val a < 0 → (ExecFloat.Binary.toNatBits (rndM m a) = 2 ^ 31 ∧ F32.val (rndM m a) = 0) ∨
        (ExecFloat.Binary.toNatBits (rndM m a) = 2 ^ 31 + 1 ∧
          F32.val (rndM m a) = -2 ^ (-149 : ℤ))) := by
  obtain ⟨hcf, hcv⟩ := F32.rndM_roundAt m h.fin h.max
  have hR := isRound_of_cellOK m (v := val a) ⟨h.fin, h.ne, Iff.rfl, h.max, h.a1, h.a2, h.a1, h.a2⟩
  unfold F32.IsRound at hR
  rw [ite_eq_left (by rw [← hcv]; exact F32.abs_val_le_max hcf)] at hR
  obtain ⟨-, -, hz⟩ := hR
  rw [← hcv] at hz
  have p0 : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
  have hga : F32.OnGrid ((2 : ℝ) ^ (-149 : ℤ)) := by
    have := F32.onGrid_of_int 1 (-149) (by norm_num) le_rfl
    rwa [Int.cast_one, one_mul] at this
  have hgb : F32.OnGrid (-(2 : ℝ) ^ (-149 : ℤ)) := F32.onGrid_neg hga
  have ra := Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hga) m
  have rb := Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hgb) m
  have r0 := Model.roundAt_zero F32.fmt m
  have hb := g_le hn
  have ha2 := h.a2
  have ha1 : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
  have hw := F32.bits32_lt (rndM m a)
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign (rndM m a) hcf
  have hsb : F32.signBit (rndM m a) = decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits (rndM m a)) := rfl
  refine ⟨hcf, fun hp => ?_, fun hn' => ?_⟩
  · rw [abs_of_pos hp] at ha2
    have hu := Model.roundAt_mono F32.fmt (show val a ≤ 2 ^ (-149 : ℤ) by linarith only [ha2, hb]) m
    have hl := Model.roundAt_mono F32.fmt hp.le m
    rw [ra, ← hcv] at hu
    rw [r0, ← hcv] at hl
    have hup : |F32.val (rndM m a)| ≤ 2 ^ (-149 : ℤ) := abs_le.2 ⟨by linarith only [hl, p0], hu⟩
    rcases tiny_word hcf hup with hw0 | hw1
    · have hv0 := s4 hw0
      left
      refine ⟨?_, hv0⟩
      have hsg := hz hv0
      rw [hsb] at hsg
      have : ¬ (2 ^ 31 ≤ ExecFloat.Binary.toNatBits (rndM m a)) := by
        intro h31
        have := hsg.1 (by simpa using h31)
        linarith only [this, hp]
      omega
    · right
      have hv := s3 (by omega)
      have h31 : ExecFloat.Binary.toNatBits (rndM m a) < 2 ^ 31 := by
        by_contra h'; push Not at h'
        have := s2 h'; exact hv (le_antisymm this hl)
      have hlt : ExecFloat.Binary.toNatBits (rndM m a) % 2 ^ 31 < 2 ^ 23 := by omega
      have := F32.abs_val_sub hlt
      rw [hw1, abs_of_nonneg hl] at this
      exact ⟨by omega, by rw [this]; norm_num⟩
  · rw [abs_of_neg hn'] at ha2
    have hu := Model.roundAt_mono F32.fmt (show val a ≤ 0 by linarith only [hn']) m
    have hl := Model.roundAt_mono F32.fmt (show -2 ^ (-149 : ℤ) ≤ val a by
      linarith only [ha2, hb]) m
    rw [r0, ← hcv] at hu
    rw [rb, ← hcv] at hl
    have hup : |F32.val (rndM m a)| ≤ 2 ^ (-149 : ℤ) := abs_le.2 ⟨by linarith only [hl], by
      linarith only [hu, p0]⟩
    rcases tiny_word hcf hup with hw0 | hw1
    · have hv0 := s4 hw0
      left
      refine ⟨?_, hv0⟩
      have hsg := hz hv0
      rw [hsb] at hsg
      have h31 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits (rndM m a) := by
        have := hsg.2 hn'
        simpa using this
      omega
    · right
      have hv := s3 (by omega)
      have h31 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits (rndM m a) := by
        by_contra h'; push Not at h'
        have := s1 h'; exact hv (le_antisymm hu this)
      have hlt : ExecFloat.Binary.toNatBits (rndM m a) % 2 ^ 31 < 2 ^ 23 := by omega
      have := F32.abs_val_sub hlt
      rw [hw1, abs_of_nonpos hu] at this
      exact ⟨by omega, by rw [← neg_neg (F32.val (rndM m a)), this]; norm_num⟩

/-- **The ends below `2^-149`**: `[+0, 2^-149]` for `a > 0`, `[-2^-149, -0]` for `a < 0`, in every
mode, for `a` in the cell `0` or `1`. -/
theorem tail2_tiny (m : Mode) {a : Binary64} {v : ℝ} {n : ℕ} (hn : n ≤ 1) (h : CellOK n a v) :
    tail2FM m a =
      if val a < 0 then endsW 0x80000001#32 0x80000000#32 else endsW 0#32 1#32 := by
  obtain ⟨hcf, hpos, hneg⟩ := tiny_c m hn h
  obtain ⟨fe, ve⟩ := F64.extM_spec m hcf
  have hlt : (a < F64.extM m (rndM m a)) ↔ val a < F32.val (rndM m a) := by
    rw [F64.lt_iff h.fin fe, ve]
  have hb := g_le hn
  have ha2 := h.a2
  rcases h.ne.lt_or_gt with hn' | hp'
  · rw [ite_eq_left hn']
    rw [abs_of_neg hn'] at ha2
    unfold tail2FM
    dsimp only
    rcases hneg hn' with ⟨hw, hv⟩ | ⟨hw, hv⟩
    · have t : decide (a < F64.extM m (rndM m a)) = true :=
        decide_eq_true (hlt.2 (by rw [hv]; exact hn'))
      have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m a)) = 0x80000000#32 := by
        rw [hw]; rfl
      rw [t, e]; rfl
    · have t : decide (a < F64.extM m (rndM m a)) = false :=
        decide_eq_false fun h' => by
          have := hlt.1 h'; rw [hv] at this; linarith only [this, ha2, hb]
      have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m a)) = 0x80000001#32 := by
        rw [hw]; rfl
      rw [t, e]; rfl
  · rw [ite_eq_right (not_lt.2 hp'.le)]
    rw [abs_of_pos hp'] at ha2
    unfold tail2FM
    dsimp only
    rcases hpos hp' with ⟨hw, hv⟩ | ⟨hw, hv⟩
    · have t : decide (a < F64.extM m (rndM m a)) = false :=
        decide_eq_false fun h' => by
          have := hlt.1 h'; rw [hv] at this; linarith only [this, hp']
      have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m a)) = 0#32 := by
        rw [hw]
      rw [t, e]; rfl
    · have t : decide (a < F64.extM m (rndM m a)) = true :=
        decide_eq_true (hlt.2 (by rw [hv]; linarith only [ha2, hb]))
      have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndM m a)) = 1#32 := by
        rw [hw]
      rw [t, e]; rfl

/-- `2^-149 ≤ g25 n` for `n ≥ 2`. -/
private theorem g_ge {n : ℕ} (hn : 2 ≤ n) : 2 ^ (-149 : ℤ) ≤ F32.g25 n := by
  unfold F32.g25
  by_cases h1 : n < 2 ^ 24
  · rw [ite_eq_left h1]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have p : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
    have := mul_le_mul_of_nonneg_right h2 p.le
    have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
    linarith only [this, e]
  · rw [ite_eq_right h1]
    have hq : 1 ≤ n / 2 ^ 24 := (Nat.one_le_div_iff (by norm_num)).2 (not_lt.1 h1)
    have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ (24 : ℤ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) := by
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (24 : ℤ) ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) := by
      have : (2 : ℝ) ^ (24 : ℤ) = ((2 ^ 24 : ℕ) : ℝ) := by norm_num
      rw [this]; exact_mod_cast Nat.le_add_right _ _
    have p : (0 : ℝ) < 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) := by positivity
    exact h2.trans (mul_le_mul_of_nonneg_right h3 p.le)

/-- **The ends of `a` enclose `v` strictly** in every mode, `a` and `v` in one cell. -/
theorem tail2_enclX_cellOK (m : Mode) {a : Binary64} {v : ℝ} {n : ℕ} (h : CellOK n a v) :
    EnclX (tail2FM m a).1 (tail2FM m a).2.1 v := by
  by_cases hn : 2 ≤ n
  · have hf : 2 ^ (-149 : ℤ) ≤ |v| := (g_ge hn).trans h.v1.le
    exact F32.tail2M_enclX_cell_signed m h.fin h.max hf h.sgn h.a1 h.a2 h.v1 h.v2
  · have hn1 : n ≤ 1 := by omega
    have hb := g_le hn1
    have p0 : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have ha1 : 0 ≤ F32.g25 n := by unfold F32.g25; split_ifs <;> positivity
    rw [tail2_tiny m hn1 h]
    rcases h.ne.lt_or_gt with hn' | hp'
    · rw [ite_eq_left hn']
      have hv : v < 0 := h.sgn.1 hn'
      have hv2 := h.v2
      rw [abs_of_neg hv] at hv2
      exact F32.enclX_min_neg hv (by linarith only [hv2, hb])
    · rw [ite_eq_right (not_lt.2 hp'.le)]
      have hv : 0 < v := by
        by_contra hv; push Not at hv
        have := h.sgn.2 (lt_of_le_of_ne hv (by
          rintro rfl; have hv1 := h.v1; rw [abs_zero] at hv1; linarith only [hv1, ha1]))
        linarith only [this, hp']
      have hv2 := h.v2
      rw [abs_of_pos hv] at hv2
      exact F32.enclX_min_pos hv (by linarith only [hv2, hb])

/-- **The ends at a listed binary64 in the cell**: `tail3FM` is `tail2FM`. -/
theorem tail3_enclX_cellOK (m : Mode) {a : Binary64} {v : ℝ} {n : ℕ} (h : CellOK n a v) :
    EnclX (tail3FM m a).1 (tail3FM m a).2.1 v := by
  rw [F32.tail3FM_eq_max m h.fin h.max, ← F32.tail2FM_eq_cell m h.fin h.max h.a1 h.a2]
  exact tail2_enclX_cellOK m h

/-- **The ends at a binary64 that is a binary32** are that value twice. -/
theorem tail3_enclX_exact (m : Mode) {a : Binary64} (ha : Fin64 a) (hmax : |val a| ≤ F32.maxR)
    (hg : F32.OnGrid (val a)) :
    EnclX (tail3FM m a).1 (tail3FM m a).2.1 (val a) := by
  rw [F32.tail3FM_eq_max m ha hmax]
  obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m ha hmax
  refine F32.tailM_exact m ha hc hcv hg ?_
  have he : F32.val (rndM m a) = val a := by
    rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
  rw [he, sub_self, abs_zero]; positivity

/-! ## Past the largest finite value -/

/-- `[M, +∞]` encloses strictly every value above the largest finite binary32. -/
theorem enclX_big {f : ℝ} (h : F32.maxR < f) :
    EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  have hE := F32.encl_max (f := f) (by rw [hM]; exact h.le)
  refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => ?_) (fun hn => absurd hn (by
    have : F32.maxR < f := h
    have h0 : 0 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [this, h0]))
  · have := F32.abs_val_le_max hz
    rw [e, abs_of_pos (by
      have h0 : 0 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
      linarith only [h, h0])] at this
    linarith only [this, h]
  · rw [hM] at e
    have h0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [e, h0]

/-- `[-∞, -M]` encloses strictly every value below the least finite binary32. -/
theorem enclX_nbig {f : ℝ} (h : f < -F32.maxR) :
    EnclX (ExecFloat.Binary.ofNatBits 0xff800000) (ExecFloat.Binary.ofNatBits 0xff7fffff) f := by
  have hE := F32.encl_neg (F32.encl_max (f := -f) (by
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
      (by decide +kernel)
    rw [v]; push_cast
    have : F32.maxR = (2 ^ 24 - 1) * 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [h, this]))
  rw [neg_neg, show -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff800000 by decide,
    show -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff7fffff by decide] at hE
  have h0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨-, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -((2 ^ 24 - 1) * 2 ^ 104))
    (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) = -F32.maxR := by
    rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num
  refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by
    linarith only [h, h0])) (fun _ _ e => ?_)
  · have := F32.abs_val_le_max hz
    rw [e, abs_of_neg (by linarith only [h, h0])] at this
    linarith only [this, h]
  · rw [hM] at e; linarith only [e, h0]

/-- The ends of `2^200` in every mode: `[M, +∞]`. -/
theorem tail2_huge (m : Mode) : tail2FM m (f64w wHuge) = endsW 0x7f7fffff#32 0x7f800000#32 := by
  cases m <;> decide +kernel

/-- The ends of `-2^200` in every mode: `[-∞, -M]`. -/
theorem tail2_nhuge (m : Mode) : tail2FM m (f64w wNHuge) = endsW 0xff800000#32 0xff7fffff#32 := by
  cases m <;> decide +kernel

private theorem min_word (ux : BitVec 32) (h : (ux &&& 0x7fffffff#32).toNat = 0x00200000) :
    ux = 0x00200000#32 ∨ ux = 0x80200000#32 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  have hl := ux.isLt
  rcases (show ux.toNat = 0x00200000 ∨ ux.toNat = 0x80200000 by omega) with e | e
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [e]; rfl))

private theorem pow2_min_pos (m : Mode) :
    tail2FM m (pow2M m 0x00200000#32 (extM m (ofW 0x00200000#32))) = tail2FM m (f64w wHuge) := by
  cases m <;> decide +kernel

private theorem pow2_min_neg (m : Mode) :
    tail2FM m (pow2M m 0x80200000#32 (extM m (ofW 0x80200000#32))) = tail2FM m (f64w wNHuge) := by
  cases m <;> decide +kernel

/-- `0 < |x| ≤ 2^-128`: the ends of the binary64 are those of `±2^200` (at `±2^-128`, of
`pow2M`). -/
theorem tail2_other_sub (m : Mode) (ux : BitVec 32)
    (h : (ux &&& 0x7fffffff#32).toNat < 0x00200001) :
    tail2FM m (otherM m ux) =
      tail2FM m (if ux.toNat < 2 ^ 31 then f64w wHuge else f64w wNHuge) := by
  by_cases h' : (ux &&& 0x7fffffff#32).toNat < 0x00200000
  · rw [other_sub m ux h']
  rcases min_word ux (by omega) with rfl | rfl
  · rw [other_pow2 m _ (by decide) (by decide), ite_eq_left (by decide)]; exact pow2_min_pos m
  · rw [other_pow2 m _ (by decide) (by decide), ite_eq_right (by decide)]; exact pow2_min_neg m

end Mathri.Tgamma
