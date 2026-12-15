/-
A binade of the binary32 `sin` or `cos` TMD proof, from its certificate (`regionGood_of`): the
blocks in chunks of `checkSin`, and the listed lanes, each checked alone (`laneSin`) or a hard case.
Every lane `J < 2^23` of the binade `E` outside the hard cases then rounds alike at both ends of
`F(x) ± b(x)` (`RegionGood`), `x = (2^23 + J)·2^(E-150)`.
-/
module

public import Mathri.F32.SinHard
import Mathri.F32.ScaleReal

@[expose] public section

namespace Mathri.LaneGeo

/-- The block and lane of each listed lane. -/
def excKeys (xs : List (Nat × Nat × Nat)) : List (Nat × Nat) := xs.map fun x => (x.1, x.2.1)

/-- The listed lanes `(b, j, q)`, `J = b·2^L + j`: a hard case (`q = 0`), or checked alone in
binade `q`. -/
def excOK (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (hard : Nat → Bool)
    (xs : List (Nat × Nat × Nat)) : Bool :=
  xs.all fun x =>
    let J := x.1 * 2 ^ cs.length + x.2.1
    if x.2.2 = 0 then hard J else laneSin C cs ds x0 J x.2.2

/-- The lanes `J` of the binade `E` whose word is listed in `hard`. -/
def hardAt (hard : List (Nat × Nat)) (E J : Nat) : Bool := hard.any fun p => p.1 == E * 2 ^ 23 + J

/-- The bound `H` on `2^96·h(x)` over the binade `E`. -/
def hSin (E : Nat) : Nat := if E ≤ 146 then 2 ^ (E - 110) else 2 ^ 6

/-- The configuration of the binade `E`. -/
def sinCfg (cos : Bool) (E : Nat) : SinCfg := { W := 200, P := 96, H := hSin E, cos := cos }

/-- The configuration of the hard cases: lanes at `2^400`. -/
def hardCfg (cos : Bool) : SinCfg := { W := 0, P := 400, H := 0, cos := cos }

/-- The enclosures of a binade, from the chain `ch`: at `2^i·d`, `i < 16`, at `2^16·2^i·d`,
`i < 7`, and at `2^(E-127)`, `d = 2^(E-150)`. -/
def csAt (P : Nat) (ch : List SQ) (E : Nat) : List SQ := powList P ch ((E : Int) - 150) 16

def dsAt (P : Nat) (ch : List SQ) (E : Nat) : List SQ := powList P ch ((E : Int) - 134) 7

def x0At (P : Nat) (ch : List SQ) (E : Nat) : SQ := pow2C P ch ((E : Int) - 127)

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- **A region, with its listed lanes**: every lane `J` that is no hard case. -/
private theorem region_cover {C : SinCfg} (hP : C.P ≤ 140) {cs ds : List SQ} {x0 : SQ} {μ d : ℝ}
    (hcs : SEncList C.P cs d) (hds : SEncList C.P ds (2 ^ cs.length * d)) (hx0 : SEnc C.P x0 μ)
    {hard : ℕ → Bool} {xs : List (ℕ × ℕ × ℕ)} {QS : List (List (List ℕ))} {G nc : ℕ}
    (hG : nc * G = 2 ^ ds.length)
    (hQ : ∀ i < nc, checkSin C cs ds x0 (excKeys xs) (G * i) (QS.getD i []) = true)
    (hl : ∀ i < nc, (QS.getD i []).length = G) (hx : excOK C cs ds x0 hard xs = true)
    {J : ℕ} (hJ : J < 2 ^ cs.length * 2 ^ ds.length) (hJh : hard J = false) {h' : ℝ}
    (hH : 2 ^ C.P * h' ≤ C.H) (h0 : 0 ≤ h') : RoundOKM C.M (C.fn (μ + J * d)) h' := by
  set L := cs.length
  have hL0 := Nat.two_pow_pos L
  have hb : J / 2 ^ L < 2 ^ ds.length := Nat.div_lt_of_lt_mul hJ
  have eJ : J / 2 ^ L * 2 ^ L + J % 2 ^ L = J := Nat.div_add_mod' J (2 ^ L)
  by_cases hm : (J / 2 ^ L, J % 2 ^ L) ∈ excKeys xs
  · obtain ⟨x, hxm, hxk⟩ := List.mem_map.1 hm
    have hxx := List.all_eq_true.1 hx x hxm
    simp only [Prod.mk.injEq] at hxk
    rw [hxk.1, hxk.2, eJ] at hxx
    dsimp only at hxx
    split at hxx
    · rw [hxx] at hJh; exact absurd hJh (by decide)
    · exact laneSin_sound hP hcs hds hx0 hb hxx hH h0
  · have hGp : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · rw [h, Nat.mul_zero] at hG; exact absurd hG (Nat.two_pow_pos _).ne
      · exact h
    set b := J / 2 ^ L
    have hi : b / G < nc := by
      rw [Nat.div_lt_iff_lt_mul hGp, hG]; exact hb
    have hc := hQ _ hi
    have hlen := hl _ hi
    have r := checkSin_sound hP hcs hds hx0 (b0 := G * (b / G)) (qss := QS.getD (b / G) [])
      (by rw [hlen, ← hG]; nlinarith [Nat.mul_le_mul_right G (Nat.succ_le_of_lt hi)])
      hc (b := b) (j := J % 2 ^ L) (Nat.mul_div_le b G)
      (by rw [hlen]; have := Nat.lt_mul_div_succ b hGp; linarith)
      (Nat.mod_lt _ hL0) hm hH h0
    rwa [eJ] at r

/-- The real of a lane: `x = (2^23 + J)·2^(E-150)`. -/
noncomputable def xOf (E J : ℕ) : ℝ := ((2 ^ 23 + J : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150)

/-- `h(x)` of the axioms. -/
noncomputable def hB (x : ℝ) : ℝ := if x < 2 ^ 20 then x / 2 ^ 80 else 1 / 2 ^ 90

/-- The function of `cos`. -/
noncomputable def fnB (cos : Bool) (t : ℝ) : ℝ := if cos then Real.cos t else Real.sin t

/-- **A binade**: every lane `J` that is no hard case. -/
def RegionGood (cos : Bool) (hard : List (ℕ × ℕ)) (E : ℕ) : Prop :=
  ∀ J < 2 ^ 23, hardAt hard E J = false → RoundOK (fnB cos (xOf E J)) (hB (xOf E J))

theorem xOf_eq (E J : ℕ) :
    xOf E J = 2 ^ ((E : ℤ) - 127) + J * 2 ^ ((E : ℤ) - 150) := by
  unfold xOf
  rw [show (E : ℤ) - 127 = 23 + ((E : ℤ) - 150) by ring, zpow_add₀ (by norm_num)]
  push_cast; norm_num; ring

theorem xOf_lt (E J : ℕ) (hJ : J < 2 ^ 23) : xOf E J < 2 ^ ((E : ℤ) - 126) := by
  unfold xOf
  have : ((2 ^ 23 + J : ℕ) : ℝ) < 2 ^ 24 := by exact_mod_cast (by omega : 2 ^ 23 + J < 2 ^ 24)
  rw [show (E : ℤ) - 126 = ((24 : ℕ) : ℤ) + ((E : ℤ) - 150) by push_cast; ring,
    zpow_add₀ (by norm_num), zpow_natCast]
  exact mul_lt_mul_of_pos_right this (two_zpow_pos' _)

theorem le_xOf (E J : ℕ) : (2 : ℝ) ^ ((E : ℤ) - 127) ≤ xOf E J := by
  rw [xOf_eq]
  have := two_zpow_pos' ((E : ℤ) - 150)
  have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  nlinarith

/-- `2^96·h(x)` is at most `hSin E`. -/
private theorem hB_le (E J : ℕ) (hE : 115 ≤ E) (hJ : J < 2 ^ 23) :
    2 ^ 96 * hB (xOf E J) ≤ (hSin E : ℝ) ∧ 0 ≤ hB (xOf E J) := by
  have hx0 : 0 < xOf E J := lt_of_lt_of_le (two_zpow_pos' _) (le_xOf E J)
  unfold hB hSin
  by_cases hE1 : E ≤ 146
  · have hx : xOf E J < 2 ^ 20 := by
      refine lt_of_lt_of_le (xOf_lt E J hJ) ?_
      calc (2 : ℝ) ^ ((E : ℤ) - 126) ≤ 2 ^ (20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 ^ 20 := by norm_num
    simp only [hx, hE1, ↓reduceIte]
    refine ⟨?_, by positivity⟩
    have e : ((2 ^ (E - 110) : ℕ) : ℝ) = 2 ^ 96 * (2 ^ ((E : ℤ) - 126) / 2 ^ 80) := by
      rw [show (E : ℤ) - 126 = ((E - 110 : ℕ) : ℤ) - 16 by omega, zpow_sub₀ (by norm_num),
        zpow_natCast]
      push_cast; field_simp
    rw [e]
    have := xOf_lt E J hJ
    gcongr
  · have hx : ¬ xOf E J < 2 ^ 20 := by
      refine not_lt.2 (le_trans ?_ (le_xOf E J))
      calc (2 : ℝ) ^ 20 = 2 ^ (20 : ℤ) := by norm_num
        _ ≤ 2 ^ ((E : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simp only [hx, hE1, ↓reduceIte]
    refine ⟨by norm_num, by positivity⟩

theorem hardAt_false {hard : List (ℕ × ℕ)} {E J : ℕ}
    (h : ∀ p ∈ hard, p.1 ≠ E * 2 ^ 23 + J) : hardAt hard E J = false := by
  unfold hardAt
  rw [List.any_eq_false]
  intro p hp; simpa using h p hp

/-- **A binade, from its certificate.** -/
theorem regionGood_of {cos : Bool} {hard : List (ℕ × ℕ)} {E : ℕ} (hE1 : 115 ≤ E) (hE2 : E ≤ 254)
    {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true) (hlen : 162 ≤ ch.length)
    {xs : List (ℕ × ℕ × ℕ)} {QS : List (List (List ℕ))}
    (hQ : ∀ i < 32, checkSin (sinCfg cos E) (csAt 96 ch E) (dsAt 96 ch E) (x0At 96 ch E)
      (excKeys xs) (4 * i) (QS.getD i []) = true)
    (hl : ∀ i < 32, (QS.getD i []).length = 4)
    (hx : excOK (sinCfg cos E) (csAt 96 ch E) (dsAt 96 ch E) (x0At 96 ch E) (hardAt hard E) xs =
      true) :
    RegionGood cos hard E := by
  intro J hJ hJh
  have hP : (96 : ℕ) ≤ pow2Q := by decide
  have hcs : SEncList 96 (csAt 96 ch E) (2 ^ ((E : ℤ) - 150)) :=
    powList_enc hP hch 16 _ (by omega) (by omega)
  have hds0 : SEncList 96 (dsAt 96 ch E) (2 ^ ((E : ℤ) - 134)) :=
    powList_enc hP hch 7 _ (by omega) (by omega)
  have hcl : (csAt 96 ch E).length = 16 := powList_length _ _ _ _
  have hdl : (dsAt 96 ch E).length = 7 := powList_length _ _ _ _
  have hds : SEncList 96 (dsAt 96 ch E) (2 ^ (csAt 96 ch E).length * 2 ^ ((E : ℤ) - 150)) := by
    rw [hcl, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    convert hds0 using 2; push_cast; ring
  have hx0 : SEnc 96 (x0At 96 ch E) (2 ^ ((E : ℤ) - 127)) := pow2C_enc hP hch (by omega) (by omega)
  obtain ⟨hH, h0⟩ := hB_le E J hE1 hJ
  have r := region_cover (C := sinCfg cos E) (by simp [sinCfg]) hcs hds hx0 (G := 4) (nc := 32)
    (by rw [hdl]; norm_num) hQ hl hx (by rw [hcl, hdl]; omega) hJh (h' := hB (xOf E J)) hH h0
  rw [← xOf_eq] at r
  replace r := roundOKM_25.1 r
  unfold RoundOK at r ⊢
  have e : (sinCfg cos E).fn (xOf E J) = fnB cos (xOf E J) := by
    unfold SinCfg.fn fnB sinCfg; rfl
  rwa [e] at r

end Mathri.F32
