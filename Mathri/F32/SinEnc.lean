/-
The signed enclosures of `Mathri.LaneGeo.SQ` and what they enclose.

* `rotS_enc`, `rgeoS_enc`: the enclosures of `t + u`, and of `t + j·d` from those at `2^i·d`.
* `pow2C_enc`: those of `cos 2^m`, `sin 2^m` for `m ≥ -35`, from the Taylor sum at `2^-35`
  (`trigOK`) and a chain of its doublings that `chainOK` checks.
-/
module

public import Mathri.F32.LaneSin
public import Mathri.F32.TrigEncReal

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- The enclosures of `2^Q·cos`, `2^Q·sin` at `2^-35 = 2^13·2^-48`, from the Taylor sum. -/
def startS (Q : Nat) : SQ :=
  let n := pow2 13
  let R := 2 * n ^ Mathri.F32.trigK
  let num := pow2 Q
  let D := Mathri.F32.tden
  ⟨(num * (Mathri.F32.tpart n 0 - Mathri.F32.tpart n 2 - R) / D : Nat),
    ((num * (Mathri.F32.tpart n 0 - Mathri.F32.tpart n 2 + R) + (D - 1)) / D : Nat),
    (num * (Mathri.F32.tpart n 1 - Mathri.F32.tpart n 3 - R) / D : Nat),
    ((num * (Mathri.F32.tpart n 1 - Mathri.F32.tpart n 3 + R) + (D - 1)) / D : Nat)⟩

/-- The fraction bits of the doubling chain. -/
def pow2Q : Nat := 400

/-- Each enclosure of the list doubles the one before (`rotS x x`), from `x`. -/
def chainOK (Q : Nat) : SQ → List SQ → Bool
  | _, [] => true
  | x, y :: ys => decide (rotS Q x x = y) && chainOK Q y ys

/-- The enclosures at `2^m`, `-35 ≤ m`, with `P` fraction bits, from the chain `ch` of the
doublings of `startS` (at `2^-34, 2^-33, …`). -/
def pow2C (P : Nat) (ch : List SQ) (m : Int) : SQ :=
  ((startS pow2Q :: ch).getD (m + 35).toNat (startS pow2Q)).trunc pow2Q P

/-- The enclosures at `2^m, 2^(m+1), …` (`L` of them). -/
def powList (P : Nat) (ch : List SQ) (m : Int) : Nat → List SQ
  | 0 => []
  | L + 1 => pow2C P ch m :: powList P ch (m + 1) L

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo Real FloatLib.Numerics.Packed

/-- `q` encloses `2^P·cos t` and `2^P·sin t`. -/
def SEnc (P : ℕ) (q : SQ) (t : ℝ) : Prop :=
  (q.cLo : ℝ) ≤ 2 ^ P * cos t ∧ 2 ^ P * cos t ≤ q.cHi ∧
    (q.sLo : ℝ) ≤ 2 ^ P * sin t ∧ 2 ^ P * sin t ≤ q.sHi

private theorem pow2_int (P : ℕ) : ((pow2 P : ℕ) : ℤ) = 2 ^ P := by rw [pow2_eq]; push_cast; rfl

private theorem ifl_le (P : ℕ) (x : ℤ) : (ifl P x : ℝ) ≤ x / 2 ^ P := by
  unfold ifl
  rw [pow2_int, le_div_iff₀ (by positivity)]
  have h := Int.ediv_mul_le x (show (2 : ℤ) ^ P ≠ 0 by positivity)
  exact_mod_cast h

private theorem le_icl (P : ℕ) (x : ℤ) : (x : ℝ) / 2 ^ P ≤ icl P x := by
  have h := ifl_le P (-x)
  unfold icl
  push_cast at h ⊢
  unfold ifl at h
  rw [neg_div] at h
  linarith

private theorem mul_ge_min {a b c d X Y : ℝ} (ha : a ≤ X) (hb : X ≤ b) (hc : c ≤ Y) (hd : Y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y := by
  rcases le_total 0 Y with hY | hY
  · have h1 : a * Y ≤ X * Y := mul_le_mul_of_nonneg_right ha hY
    rcases le_total 0 a with h0 | h0
    · have : a * c ≤ a * Y := mul_le_mul_of_nonneg_left hc h0
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (this.trans h1))
    · have : a * d ≤ a * Y := mul_le_mul_of_nonpos_left hd h0
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (this.trans h1))
  · have h1 : b * Y ≤ X * Y := mul_le_mul_of_nonpos_right hb hY
    rcases le_total 0 b with h0 | h0
    · have : b * c ≤ b * Y := mul_le_mul_of_nonneg_left hc h0
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (this.trans h1))
    · have : b * d ≤ b * Y := mul_le_mul_of_nonpos_left hd h0
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (this.trans h1))

private theorem mul_le_max {a b c d X Y : ℝ} (ha : a ≤ X) (hb : X ≤ b) (hc : c ≤ Y) (hd : Y ≤ d) :
    X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h := mul_ge_min (a := -b) (b := -a) (X := -X) (neg_le_neg hb) (neg_le_neg ha) hc hd
  have e : min (min (-b * c) (-b * d)) (min (-a * c) (-a * d)) =
      -max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    simp only [neg_mul, min_neg_neg]; rw [max_comm (max (a * c) _)]
  rw [e] at h
  linarith

private theorem mulLo_le {P : ℕ} {a b c d : ℤ} {X Y : ℝ} (ha : (a : ℝ) ≤ X) (hb : X ≤ b) (hc : (c : ℝ) ≤ Y)
    (hd : Y ≤ d) : (mulLo P a b c d : ℝ) ≤ X * Y / 2 ^ P := by
  unfold mulLo
  refine (ifl_le P _).trans ?_
  gcongr
  push_cast
  exact mul_ge_min ha hb hc hd

private theorem le_mulHi {P : ℕ} {a b c d : ℤ} {X Y : ℝ} (ha : (a : ℝ) ≤ X) (hb : X ≤ b) (hc : (c : ℝ) ≤ Y)
    (hd : Y ≤ d) : X * Y / 2 ^ P ≤ mulHi P a b c d := by
  unfold mulHi
  refine le_trans ?_ (le_icl P _)
  gcongr
  push_cast
  exact mul_le_max ha hb hc hd

/-- `rotS` encloses `t + u`. -/
theorem rotS_enc {P : ℕ} {x c : SQ} {t u : ℝ} (hx : SEnc P x t) (hc : SEnc P c u) :
    SEnc P (rotS P x c) (t + u) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have ec : 2 ^ P * cos (t + u) = (2 ^ P * cos t) * (2 ^ P * cos u) / 2 ^ P -
      (2 ^ P * sin t) * (2 ^ P * sin u) / 2 ^ P := by
    rw [cos_add]; field_simp
  have es : 2 ^ P * sin (t + u) = (2 ^ P * sin t) * (2 ^ P * cos u) / 2 ^ P +
      (2 ^ P * cos t) * (2 ^ P * sin u) / 2 ^ P := by
    rw [sin_add]; field_simp
  unfold rotS
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast
  · rw [ec]; linarith [mulLo_le (P := P) x1 x2 c1 c2, le_mulHi (P := P) x3 x4 c3 c4]
  · rw [ec]; linarith [le_mulHi (P := P) x1 x2 c1 c2, mulLo_le (P := P) x3 x4 c3 c4]
  · rw [es]; linarith [mulLo_le (P := P) x3 x4 c1 c2, mulLo_le (P := P) x1 x2 c3 c4]
  · rw [es]; linarith [le_mulHi (P := P) x3 x4 c1 c2, le_mulHi (P := P) x1 x2 c3 c4]

/-- The enclosures `cs` at `d`, `2d`, `4d`, …. -/
def SEncList (P : ℕ) : List SQ → ℝ → Prop
  | [], _ => True
  | c :: cs, d => SEnc P c d ∧ SEncList P cs (2 * d)

/-- `rgeoS` encloses `t + j·d`, `j < 2^len`. -/
theorem rgeoS_enc {P : ℕ} : ∀ (cs : List SQ) (x : SQ) (t d : ℝ) (j : ℕ), SEnc P x t →
    SEncList P cs d → j < 2 ^ cs.length → SEnc P (rgeoS P x cs j) (t + j * d)
  | [], x, t, d, j, hx, _, hj => by
    have : j = 0 := by simpa using hj
    subst this; simpa [rgeoS] using hx
  | c :: cs, x, t, d, j, hx, hl, hj => by
    obtain ⟨hc, hl⟩ := hl
    rw [rgeoS]
    have hj2 : j / 2 < 2 ^ cs.length := by
      rw [List.length_cons, pow_succ] at hj; omega
    have e : t + j * d = (t + (j % 2 : ℕ) * d) + (j / 2 : ℕ) * (2 * d) := by
      have : (j : ℝ) = (j % 2 : ℕ) + 2 * (j / 2 : ℕ) := by exact_mod_cast (Nat.mod_add_div j 2).symm
      rw [this]; ring
    rw [e]
    refine rgeoS_enc cs _ _ _ _ ?_ hl hj2
    split
    · rename_i h; rw [h]; simpa using rotS_enc hx hc
    · rename_i h; rw [show j % 2 = 0 by omega]; simpa using hx

/-- `SQ.trunc` keeps an enclosure, with fewer fraction bits. -/
private theorem trunc_enc {Q P : ℕ} (hPQ : P ≤ Q) {x : SQ} {t : ℝ} (hx : SEnc Q x t) :
    SEnc P (x.trunc Q P) t := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  have e : (2 : ℝ) ^ Q = 2 ^ P * 2 ^ (Q - P) := by rw [← pow_add]; congr 1; omega
  have hq : (0 : ℝ) < 2 ^ (Q - P) := by positivity
  have h1 : ∀ y : ℝ, 2 ^ Q * y / 2 ^ (Q - P) = 2 ^ P * y := fun y => by
    rw [e]; field_simp
  unfold SQ.trunc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (ifl_le _ _).trans ?_; rw [← h1]; gcongr
  · refine le_trans ?_ (le_icl _ _); rw [← h1]; gcongr
  · refine (ifl_le _ _).trans ?_; rw [← h1]; gcongr
  · refine le_trans ?_ (le_icl _ _); rw [← h1]; gcongr

private theorem startS_nonneg (Q : ℕ) : 0 ≤ (startS Q).cLo ∧ 0 ≤ (startS Q).cHi ∧ 0 ≤ (startS Q).sLo ∧
    0 ≤ (startS Q).sHi := ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _,
      Int.natCast_nonneg _⟩

private theorem startS_ok : trigOK pow2Q (pow2 13) 0 0 (startS pow2Q).cLo.toNat (startS pow2Q).cHi.toNat
    (startS pow2Q).sLo.toNat (startS pow2Q).sHi.toNat = true := by decide +kernel

private theorem startS_enc : SEnc pow2Q (startS pow2Q) (2 ^ (-35 : ℤ)) := by
  have h := trigOK_sound startS_ok
  simp only [pow_zero, mul_one, div_one] at h
  have e : ((pow2 13 : ℕ) : ℝ) / 2 ^ 48 = 2 ^ (-35 : ℤ) := by
    rw [pow2_eq]; push_cast
    rw [show (-35 : ℤ) = 13 - 48 by norm_num, zpow_sub₀ (by norm_num)]; norm_cast
  rw [e] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have nn : ∀ z : ℤ, 0 ≤ z → ((z.toNat : ℕ) : ℝ) = z := fun z hz => by
    exact_mod_cast Int.toNat_of_nonneg hz
  obtain ⟨n1, n2, n3, n4⟩ := startS_nonneg pow2Q
  rw [nn _ n1] at h1; rw [nn _ n2] at h2; rw [nn _ n3] at h3; rw [nn _ n4] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- A passing `chainOK` encloses `2^(i+1)·t` at position `i`. -/
private theorem chainOK_enc {Q : ℕ} : ∀ (ys : List SQ) (x : SQ) (t : ℝ), SEnc Q x t → chainOK Q x ys = true →
    ∀ i < ys.length, SEnc Q (ys.getD i x) (2 ^ (i + 1) * t)
  | [], _, _, _, _, i, hi => absurd hi (by simp)
  | y :: ys, x, t, hx, h, i, hi => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hy : SEnc Q (rotS Q x x) (2 * t) := by rw [two_mul]; exact rotS_enc hx hx
    rcases i with _ | i
    · simpa using hy
    · simp only [List.length_cons] at hi
      have := chainOK_enc ys _ _ hy h i (by omega)
      have hlt : i < ys.length := by omega
      rw [List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this ⊢
      convert this using 1
      rw [pow_succ]; ring

/-- The enclosures at `2^m`, from a passing chain. -/
theorem pow2C_enc {P : ℕ} (hP : P ≤ pow2Q) {ch : List SQ} (hch : chainOK pow2Q (startS pow2Q) ch = true)
    {m : ℤ} (hm : -35 ≤ m) (hm' : m + 35 ≤ ch.length) : SEnc P (pow2C P ch m) (2 ^ m) := by
  unfold pow2C
  refine trunc_enc hP ?_
  have e0 : (m + 35).toNat = ((m + 35).toNat - 1) + 1 ∨ (m + 35).toNat = 0 := by omega
  rcases e0 with e0 | e0
  · rw [e0, List.getD_cons_succ]
    have := chainOK_enc ch _ _ startS_enc hch ((m + 35).toNat - 1) (by omega)
    convert this using 1
    rw [← e0, ← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
    congr 1; ring
  · rw [e0]
    have : m = -35 := by omega
    subst this; simpa using startS_enc

/-- The enclosures of `powList`. -/
theorem powList_enc {P : ℕ} (hP : P ≤ pow2Q) {ch : List SQ}
    (hch : chainOK pow2Q (startS pow2Q) ch = true) :
    ∀ (L : ℕ) (m : ℤ), -35 ≤ m → m + L + 34 ≤ ch.length →
      SEncList P (powList P ch m L) (2 ^ m)
  | 0, _, _, _ => trivial
  | L + 1, m, hm, hL => by
    refine ⟨pow2C_enc hP hch hm (by push_cast at hL; omega), ?_⟩
    have := powList_enc hP hch L (m + 1) (by omega) (by push_cast at hL ⊢; omega)
    rwa [zpow_add_one₀ (by norm_num), mul_comm] at this

theorem powList_length (P : ℕ) (ch : List SQ) : ∀ (L : ℕ) (m : ℤ), (powList P ch m L).length = L
  | 0, _ => rfl
  | L + 1, m => by simp [powList, powList_length P ch L (m + 1)]

end Mathri.F32
