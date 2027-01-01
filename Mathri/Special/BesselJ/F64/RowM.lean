/-
The checks of a row of the binary64 Bessel functions in any rounding mode (`KerM.lean`), as `regX` and `zerOK` (`Row.lean`) in
round-to-nearest: the pair is within `|F|/X` of the function, with `l` at most `2^51/X·|F|` (`PairG`), from which the last addition
of a directed mode, `Mathri.F64.fixDD`, gives one of its two neighbours (`PairG.fix`).
-/
module

public import Mathri.Special.BesselJ.F64.KerM
public import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.IR Mathri.Special.F64 Mathri.Poly Mathri.Erf FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The pair of the row at `z` against the value `V`. -/
def PairG (m : Mode) (ws : List ℕ) (z : Binary64) (X : ℕ) (V : ℝ) : Prop :=
  Fin64 (kerVM m (wf ws) z).1 ∧ Fin64 (kerVM m (wf ws) z).2 ∧ 1 / 2 ^ 320 ≤ |V| ∧
    |val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - V| * X ≤ |V| ∧ |val (kerVM m (wf ws) z).2| * X ≤ 2 ^ 51 * |V|

/-- The bound of the error, `2^54·64/63` and a little. -/
def XM : ℕ := 18300341342965826

private theorem fix_lo {v w s t e q n : ℝ} (a : v - w ≤ e) (a1 : w ≤ s + t) (e2 : e ≤ v / 8) (l : t ≤ v / 8) (lo : q ≤ v) (n1 : n ≤ q * (1 / 2)) (h : 0 ≤ v) : n ≤ s := by
  linarith only [a, a1, e2, l, lo, n1, h]

private theorem fix_hi {v w s t e q n : ℝ} (a : w - v ≤ e) (a1 : s - t ≤ w) (e2 : e ≤ v / 8) (l : t ≤ v / 8) (hi : v ≤ q) (n1 : q * 2 ≤ n) (h : 0 ≤ v) : s ≤ n := by
  linarith only [a, a1, e2, l, hi, n1, h]

theorem PairG.fix {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {ws : List ℕ} {z : Binary64} {V : ℝ} (h : PairG m ws z XM V)
    (hV : |V| ≤ 2 ^ 10) : Fin64 (fixDD m (kerVM m (wf ws) z).1 (kerVM m (wf ws) z).2) ∧
      |val (fixDD m (kerVM m (wf ws) z).1 (kerVM m (wf ws) z).2) - V| ≤ ulp V := by
  obtain ⟨f1, f2, lo, e, l⟩ := h
  generalize (kerVM m (wf ws) z).1 = s at *
  generalize (kerVM m (wf ws) z).2 = t at *
  rw [show ((XM : ℕ) : ℝ) = 18300341342965826 by unfold XM; norm_num] at e l
  have e' : |val s + val t - V| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V| := by
    norm_num at e ⊢; linarith only [e, abs_nonneg V]
  have l' : |val t| ≤ |V| / 8 := by norm_num at l ⊢; linarith only [l, abs_nonneg V]
  have a := abs_sub_abs_le_abs_sub V (val s + val t)
  have b := abs_sub_abs_le_abs_sub (val s + val t) V
  rw [abs_sub_comm] at a
  have a1 := abs_add_le (val s) (val t)
  have b1 := abs_sub_abs_le_abs_sub (val s) (-val t)
  rw [abs_neg, sub_neg_eq_add] at b1
  have e2 : |val s + val t - V| ≤ |V| / 8 := e'.trans (by norm_num; linarith only [abs_nonneg V])
  have n1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 320 * (1 / 2) := by norm_num
  have n2 : (2 : ℝ) ^ 10 * 2 ≤ 2 ^ (1000 : ℤ) := by norm_num
  refine fixDD_faithful hm f1 f2 ?_ ?_ ?_ ?_ e'
  · exact fix_lo a a1 e2 l' lo n1 (abs_nonneg V)
  · exact fix_hi b b1 e2 l' hV n2 (abs_nonneg V)
  · linarith only [a, a1, e2, l', abs_nonneg V]
  · exact n1.trans (by linarith only [lo, abs_nonneg V])

/-- From the kernel's error `E`, the polynomial's `d` and a lower bound `l` of the function, in units of `2^-K`. -/
theorem pairG_of {m : Mode} {ws : List ℕ} {z : Binary64} {E V e d l : ℝ} {K X : ℕ} (hk : KerG m ws z E) (hE : 2 ^ K * E ≤ e)
    (hd : |2 ^ K * rowT ws (val z) - 2 ^ K * V| ≤ d) (h : (e + d) * X ≤ l) (hl : l ≤ 2 ^ K * |V|) (he : 1 / 2 ^ 60 ≤ e) (hK : K ≤ 256) (hX : 0 < X) :
    PairG m ws z X V := by
  obtain ⟨f1, f2, k1, k2⟩ := hk
  have p : (0 : ℝ) < 2 ^ K := by positivity
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have d0 := (abs_nonneg _).trans hd
  have e0 : 0 < e := lt_of_lt_of_le (by positivity) he
  have dX := mul_nonneg d0 (zero_le_one.trans hX')
  have t1 : e * X ≤ 2 ^ K * |V| := by linarith only [h, hl, dX]
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · have a1 := mul_le_mul_of_nonneg_left hX' e0.le
    have a2 : (2 : ℝ) ^ K ≤ 2 ^ 256 := pow_le_pow_right₀ (by norm_num) hK
    have a3 := mul_le_mul_of_nonneg_right a2 (abs_nonneg V)
    have a4 : 1 / 2 ^ 60 ≤ 2 ^ 256 * |V| := by linarith only [a1, a3, t1, he]
    have a5 : (1 : ℝ) / 2 ^ 320 * 2 ^ 256 ≤ 1 / 2 ^ 60 := by norm_num
    exact le_of_mul_le_mul_right (a5.trans (a4.trans (le_of_eq (mul_comm _ _)))) (by positivity)
  · have a := abs_add_le (2 ^ K * (val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - rowT ws (val z))) (2 ^ K * rowT ws (val z) - 2 ^ K * V)
    rw [show 2 ^ K * (val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - rowT ws (val z)) + (2 ^ K * rowT ws (val z) - 2 ^ K * V) =
      2 ^ K * (val (kerVM m (wf ws) z).1 + val (kerVM m (wf ws) z).2 - V) by ring, abs_mul, abs_mul, abs_of_pos p] at a
    have b := mul_le_mul_of_nonneg_right (a.trans (add_le_add ((mul_le_mul_of_nonneg_left k1 p.le).trans hE) hd)) (zero_le_one.trans hX')
    refine le_of_mul_le_mul_left ?_ p
    linarith only [b, h, hl]
  · have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k2 p.le) (zero_le_one.trans hX')
    have c := mul_le_mul_of_nonneg_right hE (zero_le_one.trans hX')
    refine le_of_mul_le_mul_left ?_ p
    linarith only [b, c, t1]

/-! ## A row without a zero -/

/-- `regX` in every mode. -/
def regXM (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r : ℕ) (C : RC) : Bool :=
  polOK K ws q C.s C.b C.w C.E && kerOKM (zR C.s (C.b.natAbs + C.w.natAbs)) ws C.Er &&
    decide (40 ≤ K ∧ K ≤ 256 ∧ C.s ≤ 256) &&
    lowL C.s (shr (K - 40) q) C.m (C.b + C.w) C.l (C.b - C.w) &&
    decide (((erK K C.Er + dC K ws q r) * 2 ^ C.s + (C.b.natAbs + C.w.natAbs) * (eP K C.E + B + 2)) * X +
      (2 ^ (K - 40) * 2 + r + B) * 2 ^ C.s ≤ 2 ^ (K - 40) * C.m * 2 ^ C.s)

private theorem reg_lowM {F : ℝ → ℝ} {c : ℝ} {K : ℕ} {q : List ℤ} {B r : ℕ} {C : RC} (hF : Loc F c K q B r C.s C.b C.w)
    (hl : lowL C.s (shr (K - 40) q) C.m (C.b + C.w) C.l (C.b - C.w) = true) {z : ℝ} (hz : |z| ≤ 1 / 2)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ z) (h2 : z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s) :
    (2 : ℝ) ^ (K - 40) * C.m - (2 ^ (K - 40) * 2 + r + B) ≤ 2 ^ K * |F (c + z)| := by
  have g1 := lowL_spec (t := z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
  have g2 := shr_err (h := K - 40) hz q
  have g3 := hF _ h1 h2
  have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have bz : |z| * B ≤ B := mul_le_of_le_one_left (Nat.cast_nonneg _) (hz.trans (by norm_num))
  have g5 := mul_le_mul_of_nonneg_left g1 hh.le
  have a1 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q) z) (2 ^ K * F (c + z))
  have a2 : |2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z)| ≤ 2 ^ (K - 40) * 2 + r + B := by
    rw [show 2 ^ (K - 40) * ev (shr (K - 40) q) z - 2 ^ K * F (c + z) =
      -(ev q z - 2 ^ (K - 40) * ev (shr (K - 40) q) z) - (2 ^ K * F (c + z) - ev q z) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [g2, g3, bz]
  rw [abs_mul, abs_of_pos hh, abs_mul, abs_of_pos hK1] at a1
  linarith only [a1, a2, g5]

private theorem erK_ge (K Er : ℕ) : (1 : ℝ) ≤ erK K Er := by unfold erK; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (Er / 2 ^ (256 - K))]

private theorem erK_mul {K Er : ℕ} (hK : K ≤ 256) : 2 ^ K * ((Er : ℝ) / 2 ^ 256) ≤ erK K Er := by
  have t := erK_spec hK (v := (Er : ℝ) / 2 ^ 256) (by rw [abs_of_nonneg (by positivity)])
  rwa [abs_of_nonneg (by positivity)] at t

/-- **A row without a zero.** -/
theorem regXM_spec (m : Mode) {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC} (hX : 0 < X)
    (hF : Loc F c K q B r C.s C.b C.w) (h : regXM X K ws q B r C = true) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s)
    (zb : wv (ws.getD 2 0) = 0 ∨ val z = 0 ∨ 1 / 2 ^ 60 ≤ |val z|) : PairG m ws z X (F (c + val z)) := by
  simp only [regXM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hk⟩, -, hK, hs⟩, hl⟩, hE⟩ := h
  obtain ⟨hz, k1⟩ := polOK_spec hF hp h1 h2
  have hw := win_le h1 h2
  have g := ker_closeM m hk (zR_good hs fz hw) (hz.trans (by norm_num)) zb
  have hs0 : (0 : ℝ) < 2 ^ C.s := by positivity
  have hE' := (Nat.cast_le (α := ℝ)).2 hE
  push_cast at hE' hw k1
  refine pairG_of g (erK_mul hK) k1 ?_ (reg_lowM hF hl hz h1 h2) ((by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1).trans (erK_ge K C.Er)) hK hX
  rw [le_div_iff₀ hs0] at hw
  have hS : (0 : ℝ) ≤ ((eP K C.E : ℝ) + B + 2) * X := by positivity
  have b := mul_le_mul_of_nonneg_right hw hS
  refine le_of_mul_le_mul_right ?_ hs0
  linarith only [b, hE']

/-! ## A row next to a zero -/

/-- The check for `2^-n ≤ |z| ≤ 2^-k`. -/
def zerKM (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m k n Er : ℕ) : Bool :=
  relOKM k n ws Er &&
    decide ((dC K ws q r * X + (q.headD 0).natAbs + r) * 2 ^ n + (erK K Er + E + B + 2) * X + B + 2 ^ (K - 40) * 2 ≤
      2 ^ (K - 40) * m)

/-- The check for `u'/2^s ≤ |z| ≤ u/2^s`. -/
def zerKM' (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m s u' u Er : ℕ) : Bool :=
  decide (0 < u') && kerOKM (zB s u' u) ws Er &&
    decide (((erK K Er + dC K ws q r) * X + (q.headD 0).natAbs + r) * 2 ^ s + u' * ((E + B + 2) * X + B + 2 ^ (K - 40) * 2) ≤
      u' * (2 ^ (K - 40) * m))

/-- `zerKM'` for the intervals that end at `u` and the lower ends before it, down to `2^-k`. -/
def zerUM (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r E m s k : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], u => decide (u * 2 ^ k ≤ 2 ^ s)
  | (u', e) :: us, u => zerKM' X K ws q B r E m s u' u e && zerUM X K ws q B r E m s k us u'

theorem zerUM_spec {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r E m s k : ℕ} {z : ℝ} : ∀ (us : List (ℕ × ℕ)) (u : ℕ),
    zerUM X K ws q B r E m s k us u = true → |z| ≤ (u : ℝ) / 2 ^ s → |z| ≤ 1 / 2 ^ k ∨
      ∃ u' u e, zerKM' X K ws q B r E m s u' u e = true ∧ |z| ≤ (u : ℝ) / 2 ^ s ∧ (u' : ℝ) / 2 ^ s ≤ |z|
  | [], u, h, h1 => .inl (h1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast of_decide_eq_true h))
  | (u', e) :: us, u, h, h1 => by
    rw [zerUM, Bool.and_eq_true] at h
    rcases le_total ((u' : ℝ) / 2 ^ s) |z| with h3 | h3
    · exact .inr ⟨u', u, e, h.1, h1, h3⟩
    · exact zerUM_spec us u' h.2 h3

/-- The check: `C.m` is a lower bound of the slope in units of `2^-40`, `C.k` the first `k`, `es` the errors, `C.Er` the
error at the center; with `nc`, nothing is claimed at `z = 0`; the error is at most `|F|/X`. -/
def zerOKM (nc : Bool) (X K : ℕ) (ws : List ℕ) (q : List ℤ) (B r : ℕ) (C : RC) (us : List (ℕ × ℕ)) (n Er : ℕ) : Bool :=
  polOK K ws q C.s C.b C.w C.E && decide (40 ≤ K ∧ K ≤ 256 ∧ C.s ≤ 256) &&
    lowL C.s (shr (K - 40) q.tail) C.m (C.b + C.w) C.l (C.b - C.w) &&
    zerUM X K ws q B r (eP K C.E) C.m C.s C.k us (C.b.natAbs + C.w.natAbs) &&
    (nc || (kerOKM ⟨0, 0, 0, 0, 1074⟩ ws C.Er && decide ((erK K C.Er + dC K ws q r) * X + r ≤ (q.headD 0).natAbs))) &&
    zerKM X K ws q B r (eP K C.E) C.m C.k n Er

/-- **A row next to a zero.** -/
theorem zerOKM_spec (m : Mode) {F : ℝ → ℝ} {c : ℝ} {X K : ℕ} {ws : List ℕ} {q : List ℤ} {B r : ℕ} {C : RC} {us : List (ℕ × ℕ)} {n Er : ℕ} {nc : Bool} (hX : 0 < X)
    (hF : Loc F c K q B r C.s C.b C.w) (h : zerOKM nc X K ws q B r C us n Er = true) {z : Binary64} (fz : Fin64 z)
    (h1 : ((C.b : ℝ) - C.w) / 2 ^ C.s ≤ val z) (h2 : val z ≤ ((C.b : ℝ) + C.w) / 2 ^ C.s)
    (hg : (val z = 0 ∧ nc = false) ∨ 1 / 2 ^ n ≤ |val z|) (hn : n ≤ 60) :
    PairG m ws z X (F (c + val z)) := by
  simp only [zerOKM, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hK0, hK, hs⟩, hl⟩, hw⟩, hct⟩, hz⟩ := h
  obtain ⟨hz2, k1⟩ := polOK_spec hF hp h1 h2
  have hK1 : (0 : ℝ) < 2 ^ K := by positivity
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hz1 : |val z| ≤ 1 := hz2.trans (by norm_num)
  have q0 : |((q.headD 0 : ℤ) : ℝ)| = ((q.headD 0).natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  have zb : wv (ws.getD 2 0) = 0 ∨ val z = 0 ∨ 1 / 2 ^ 60 ≤ |val z| :=
    .inr (hg.imp And.left fun h => (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans h)
  rcases hg with ⟨h0, hnc⟩ | hg
  · obtain ⟨hk0, hE0⟩ := hct.resolve_left (by rw [hnc]; exact Bool.false_ne_true)
    have g := ker_closeM m hk0 (good_of fz (by simp [h0]) (by simp) (by simp) fun h => absurd h (lt_irrefl _)) hz1 zb
    refine pairG_of g (erK_mul hK) k1 (l := (q.headD 0).natAbs - r) ?_ ?_ ((by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1).trans (erK_ge K C.Er)) hK hX
    rotate_left
    · have g4 := hF _ h1 h2
      rw [ev_head, h0, add_zero, abs_zero, zero_mul, zero_mul, add_zero, add_zero] at g4
      rw [h0, add_zero, ← q0, ← abs_of_pos hK1, ← abs_mul]
      have := abs_sub_abs_le_abs_sub ((q.headD 0 : ℤ) : ℝ) (2 ^ K * F c)
      rw [abs_sub_comm] at this
      linarith only [this, g4]
    · have hE' := (Nat.cast_le (α := ℝ)).2 hE0
      push_cast at hE'
      rw [h0, abs_zero, zero_mul]
      linarith only [hE']
  · -- `|F|` from the slope
    have hlow : |val z| * (2 ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 - B) - (q.headD 0).natAbs - r ≤ 2 ^ K * |F (c + val z)| := by
      have g1 := lowL_spec (t := val z) (by push_cast; exact h2) C.l (C.b - C.w) hl (by push_cast; exact h1)
      have g2 := shr_err (h := K - 40) hz2 q.tail
      have g3 := hF _ h1 h2
      have hh : (0 : ℝ) < 2 ^ (K - 40) := by positivity
      have a0 := abs_sub_abs_le_abs_sub (2 ^ (K - 40) * ev (shr (K - 40) q.tail) (val z)) (ev q.tail (val z))
      rw [abs_mul, abs_of_pos hh, abs_sub_comm] at a0
      have g5 := mul_le_mul_of_nonneg_left g1 hh.le
      have g6 : (2 : ℝ) ^ (K - 40) * C.m - 2 ^ (K - 40) * 2 ≤ |ev q.tail (val z)| := by linarith only [a0, g2, g5]
      have g7 := mul_le_mul_of_nonneg_left g6 (abs_nonneg (val z))
      rw [← abs_mul] at g7
      have a1 : |val z * ev q.tail (val z)| ≤ 2 ^ K * |F (c + val z)| + |val z| * B + r + (q.headD 0).natAbs := by
        rw [← q0, ← abs_of_pos hK1, ← abs_mul,
          show val z * ev q.tail (val z) = 2 ^ K * F (c + val z) - (2 ^ K * F (c + val z) - ev q (val z)) -
            (q.headD 0 : ℤ) by rw [ev_head q]; ring]
        refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
        linarith only [g3]
      linarith only [a1, g7]
    rcases zerUM_spec us _ hw (win_le h1 h2) with hz3 | ⟨u', u, e, hk, z1, z2⟩
    · simp only [zerKM, Bool.and_eq_true, decide_eq_true_eq] at hz
      obtain ⟨hk2, hk3⟩ := hz
      have g := ker_relM m hk2 fz hz3 hg
      refine pairG_of g (e := |val z| * erK K Er) ?_ k1 ?_ hlow ?_ hK hX
      · have t2 := mul_le_mul_of_nonneg_left (erK_mul (Er := Er) hK) (abs_nonneg (val z))
        linarith only [t2]
      swap
      · have t2 := mul_le_mul_of_nonneg_left (erK_ge K Er) (abs_nonneg (val z))
        rw [mul_one] at t2
        exact ((div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)).trans hg).trans t2
      have hE' := (Nat.cast_le (α := ℝ)).2 hk3
      push_cast at hE'
      have o : 1 ≤ |val z| * 2 ^ n := by rwa [div_le_iff₀ (by positivity)] at hg
      have hA : (0 : ℝ) ≤ (dC K ws q r : ℝ) * X + (q.headD 0).natAbs + r := by positivity
      have p1 := mul_le_mul_of_nonneg_left o hA
      have p2 := mul_le_mul_of_nonneg_left hE' (abs_nonneg (val z))
      push_cast
      linarith only [p1, p2]
    · simp only [zerKM', Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
      have g := ker_closeM m hk2 (zB_good hs fz z1 z2) hz1 zb
      refine pairG_of g (erK_mul hK) k1 ?_ hlow ((by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1).trans (erK_ge K e)) hK hX
      have hE' := (Nat.cast_le (α := ℝ)).2 hk3
      push_cast at hE'
      have u0 : (0 : ℝ) < u' := by exact_mod_cast hk1
      have o : (u' : ℝ) ≤ |val z| * 2 ^ C.s := by rwa [div_le_iff₀ (by positivity)] at z2
      have hA : (0 : ℝ) ≤ ((erK K e : ℝ) + dC K ws q r) * X + (q.headD 0).natAbs + r := by positivity
      have p1 := mul_le_mul_of_nonneg_left o hA
      have p2 := mul_le_mul_of_nonneg_left hE' (abs_nonneg (val z))
      refine le_of_mul_le_mul_left ?_ u0
      push_cast
      linarith only [p1, p2]

end Mathri.Special.BesselJ.F64
