/-
`artanh x = λ·log(1 + x) - λ·log(1 - x)`, `λ = 1/2`, by the kernel `LK` of the binary32 logarithms at both
arguments, which are exact in binary64 (docs/asinhf.md): no division, two rows of the table in place of one.

With `v, w = 1 ± x = 2^e·z`, the parts `T = e·(λ·log 2) + L[j]` and `p = z·P[j] - λ + …` of the kernel
(`Mathri.Log.LK.lkTM`, `lkPM`), and `t = T(v) - T(w)`, `q = p(v) - p(w)`:

    (t - 2^-38) + q  ≤  artanh x  ≤  (t + 2^-38) + q

and the result is the rounding of both ends, in any mode, where they are not apart (`df_isRound`). `t` is
ready before `q`, so the bracket takes no time of its own.
-/
module

public import Mathri.Log.F32.CR.LK.Spec
import Mathri.Asinh.HalfReal
import Mathri.Asinh.Spec
import Mathri.Log.F32.CR.LK.OnePlus
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkTM lkPM tabAt rowIx sigF wBr lk_word lk_w lk_poly lk_T rnd_le
  isRound_of_bracket slowIR slowIR_evalM)

section
variable (m : Mode) (W : Words)

/-- The argument of the polynomial. -/
def dfW (iv : BitVec 64) : Binary64 := fma64M m (sigF iv) (tabAt W.tab (rowIx iv)) (f64w W.nlam)

def dfT (v w : Binary64) : Binary64 := sub64M m (lkTM m W (bits64 v)) (lkTM m W (bits64 w))

def dfQ (v w : Binary64) : Binary64 :=
  sub64M m (lkPM m W (dfW m W (bits64 v))) (lkPM m W (dfW m W (bits64 w)))

/-- The lower and the upper end. -/
def dfLo (v w : Binary64) : Binary64 := add64M m (sub64M m (dfT m W v w) (f64w wBr)) (dfQ m W v w)
def dfHi (v w : Binary64) : Binary64 := add64M m (add64M m (dfT m W v w) (f64w wBr)) (dfQ m W v w)

end

/-! ## The programs of the parts -/

/-- The polynomial `w + w²·(q0 + w·q1)` at `w`. -/
def polyIR (W : Words) {Γ : List Ty} (w : Exp Γ .f64) : Exp Γ .f64 :=
  .fma64 (.mul64 w w) (.fma64 w (.f64 W.q1) (.f64 W.q0)) w

/-- `T`, the exponent and the table, of the word `iv` with the row `ix`. -/
def tabIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ix : Exp Γ .u32) : Exp Γ .f64 :=
  .fma64 (.cvt64 (.shr iv 52)) (.f64 W.k) (.ofBits64 (.table "" W.tab (.or ix (.word 1#32))))

/-- `w = z·P[j] - λ`. -/
def argIR (W : Words) {Γ : List Ty} (iv : Exp Γ .u64) (ix : Exp Γ .u32) : Exp Γ .f64 :=
  .fma64 (.ofBits64 (.or (.and iv (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
    (.ofBits64 (.table "" W.tab ix)) (.f64 W.nlam)

section
variable (m : Mode) (W : Words) {Γ : List Ty} (ρ : Env Γ)

theorem argIR_evalM (iv : Exp Γ .u64) (ix : Exp Γ .u32) :
    (argIR W iv ix).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      fma64M m (sigF (iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ))
        (tabAt W.tab (ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)) (f64w W.nlam) := rfl

theorem tabIR_evalM (iv : Exp Γ .u64) (ix : Exp Γ .u32) :
    (tabIR W iv ix).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      fma64M m (cvt64M m (iv.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ >>> 52)) (f64w W.k)
        (tabAt W.tab (ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ ||| 1#32)) := rfl

theorem polyIR_evalM (w : Exp Γ .f64) :
    (polyIR W w).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lkPM m W (w.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

end

/-! ## The errors -/

/-- **The parts of the kernel** at `v`: `T + p` is `λ·log v - 2^-39` within `131·10^-14`. -/
theorem lk_parts (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (lkTM m W (bits64 v)) ∧ |val (lkTM m W (bits64 v))| ≤ 170 ∧
      Fin64 (lkPM m W (dfW m W (bits64 v))) ∧ |val (lkPM m W (dfW m W (bits64 v)))| ≤ 1 / 100 ∧
      |val (lkTM m W (bits64 v)) + val (lkPM m W (dfW m W (bits64 v))) -
        (lam * Real.log (val v) - 1 / 2 ^ 39)| ≤ 131 / 10 ^ 14 := by
  obtain ⟨E, j, hE1, hE2, hj, kE, kj, kj1, fZ, z1, z2, zl, zh, hv⟩ := lk_word fv h1 h2
  obtain ⟨r, r0, r1, hω, fP, hP, fL, hL⟩ := h.row j hj
  unfold dfW
  set Z := sigF (bits64 v) with hZ
  have hw0 := hω _ zl zh
  have lp : 0 < lam := by linarith only [h.lam0]
  have tP : tabAt W.tab (rowIx (bits64 v)) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat := by
    unfold tabAt; rw [kj, h.len, Nat.mod_eq_of_lt (by omega)]
  have tL : tabAt W.tab (rowIx (bits64 v) ||| 1#32) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat := by
    unfold tabAt; rw [kj1, h.len, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fw, ew⟩ := lk_w m h.lam1 lp fZ z1 z2 r0 r1 hw0 fP hP h.nlam.1 h.nlam.2
  obtain ⟨fp, ep, bp⟩ := lk_poly m h fw hw0 ew
  have hr2 : 249 / 500 ≤ r := by
    have a := (abs_le.1 hw0).1
    have b := mul_le_mul_of_nonneg_right z2 r0.le
    linarith only [a, b]
  have hlr : |lam * Real.log r| ≤ 2 := by
    obtain ⟨a, b⟩ := Mathri.Real.log_bounds r0
    have c : 1 / r ≤ 500 / 249 := by rw [div_le_div_iff₀ r0 (by norm_num)]; linarith only [hr2]
    have d : |Real.log r| ≤ 4 / 3 := by
      rw [abs_le]; constructor <;> linarith only [a, b, c, r1]
    exact (pm (abs_le.2 ⟨by linarith only [lp], h.lam1⟩) d).trans (by norm_num)
  obtain ⟨fA, vA⟩ := cvt64M_small m (a := bits64 v >>> 52) (by rw [kE]; omega)
  rw [kE] at vA
  obtain ⟨fT, eT, bT⟩ := lk_T m h hE1 hE2 fA vA fL hL hlr
  rw [← tL] at fT eT bT
  rw [← tP] at fp ep bp
  have hz0 : 0 < val Z := by linarith only [z1]
  have hlog : lam * Real.log (val v) = ((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r +
      lam * Real.log (1 + (val Z * r - 1)) := by
    rw [hv, Real.log_mul (by positivity) hz0.ne', Real.log_zpow,
      show 1 + (val Z * r - 1) = val Z * r by ring, Real.log_mul hz0.ne' r0.ne']
    push_cast; ring
  refine ⟨fT, bT, fp, bp, ?_⟩
  rw [hlog, show lkTM m W (bits64 v) = fma64M m (cvt64M m (bits64 v >>> 52)) (f64w W.k)
    (tabAt W.tab (rowIx (bits64 v) ||| 1#32)) from rfl]
  rw [abs_le] at eT ep ⊢
  constructor <;> linarith only [eT.1, eT.2, ep.1, ep.2]

/-- **The ends** enclose `λ·log v - λ·log w`. -/
theorem df_spec (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v w : Binary64}
    (fv : Fin64 v) (v1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (v2 : val v < (2 : ℝ) ^ (129 : ℤ))
    (fw : Fin64 w) (w1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val w) (w2 : val w < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (dfLo m W v w) ∧ Fin64 (dfHi m W v w) ∧ |val (dfLo m W v w)| ≤ 400 ∧ |val (dfHi m W v w)| ≤ 400 ∧
      val (dfLo m W v w) + 1 / 2 ^ 42 ≤ lam * Real.log (val v) - lam * Real.log (val w) ∧
      lam * Real.log (val v) - lam * Real.log (val w) + 1 / 2 ^ 42 ≤ val (dfHi m W v w) := by
  obtain ⟨fT, bT, fp, bp, e⟩ := lk_parts m h fv v1 v2
  obtain ⟨fT', bT', fp', bp', e'⟩ := lk_parts m h fw w1 w2
  obtain ⟨fb, vb⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  have vb' : val (f64w wBr) = 1 / 2 ^ 38 := by rw [vb]; push_cast; ring
  have b38 : |val (f64w wBr)| ≤ 1 := by rw [vb']; norm_num
  have big : ∀ {z : ℝ}, |z| ≤ 1000 → |z| ≤ 2 ^ (1023 : ℤ) := fun hz =>
    hz.trans ((by norm_num : (1000 : ℝ) ≤ 2 ^ (10 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have k : ∀ {r z B : ℝ}, |r - z| ≤ 2 * u * |z| + 2 * η → |z| ≤ B → B ≤ 400 →
      |r - z| ≤ 90 / 10 ^ 15 := fun h1 h2 h3 => (rnd_le h1 (h2.trans h3)).trans (by norm_num)
  have tri := fun a b : ℝ => abs_sub a b
  -- `t`, `q`
  have b1 := (tri (val (lkTM m W (bits64 v))) (val (lkTM m W (bits64 w)))).trans (add_le_add bT bT')
  have b2 := (tri (val (lkPM m W (dfW m W (bits64 v)))) (val (lkPM m W (dfW m W (bits64 w))))).trans
    (add_le_add bp bp')
  obtain ⟨ft, et⟩ := subM_err m fT fT' (big (b1.trans (by norm_num)))
  obtain ⟨fq, eq⟩ := subM_err m fp fp' (big (b2.trans (by norm_num)))
  have et' := k et b1 (by norm_num)
  have eq' := k eq b2 (by norm_num)
  have at' : |val (dfT m W v w)| ≤ 341 := (abs_le_of_sub et').trans (by linarith only [b1])
  have aq' : |val (dfQ m W v w)| ≤ 1 := (abs_le_of_sub eq').trans (by linarith only [b2])
  change |val (dfT m W v w) - _| ≤ _ at et'
  change |val (dfQ m W v w) - _| ≤ _ at eq'
  -- the two shifted `t`
  have b3 := (tri (val (dfT m W v w)) (val (f64w wBr))).trans (add_le_add at' b38)
  have b4 := (abs_add_le (val (dfT m W v w)) (val (f64w wBr))).trans (add_le_add at' b38)
  obtain ⟨fl, el⟩ := subM_err m ft fb (big (b3.trans (by norm_num)))
  obtain ⟨fh, eh, -⟩ := rm_add m ft fb at' b38 (by norm_num)
  have el' : |val (sub64M m (dfT m W v w) (f64w wBr)) - (val (dfT m W v w) - val (f64w wBr))| ≤
    90 / 10 ^ 15 := k el b3 (by norm_num)
  have eh' : |val (add64M m (dfT m W v w) (f64w wBr)) - (val (dfT m W v w) + val (f64w wBr))| ≤
    90 / 10 ^ 15 := k eh b4 (by norm_num)
  have al' : |val (sub64M m (dfT m W v w) (f64w wBr))| ≤ 343 :=
    (abs_le_of_sub el').trans (by linarith only [b3])
  have ah' : |val (add64M m (dfT m W v w) (f64w wBr))| ≤ 343 :=
    (abs_le_of_sub eh').trans (by linarith only [b4])
  -- the ends
  have b5 := (abs_add_le _ _).trans (add_le_add al' aq')
  have b6 := (abs_add_le _ _).trans (add_le_add ah' aq')
  obtain ⟨gl, kl, -⟩ := rm_add m fl fq al' aq' (by norm_num)
  obtain ⟨gh, kh, -⟩ := rm_add m fh fq ah' aq' (by norm_num)
  have kl' : |val (dfLo m W v w) - (val (sub64M m (dfT m W v w) (f64w wBr)) + val (dfQ m W v w))| ≤
    90 / 10 ^ 15 := k kl b5 (by norm_num)
  have kh' : |val (dfHi m W v w) - (val (add64M m (dfT m W v w) (f64w wBr)) + val (dfQ m W v w))| ≤
    90 / 10 ^ 15 := k kh b6 (by norm_num)
  refine ⟨gl, gh, (abs_le_of_sub kl').trans (by linarith only [b5]),
    (abs_le_of_sub kh').trans (by linarith only [b6]), ?_, ?_⟩
  · rw [vb'] at el'
    rw [abs_le] at e e' et' eq' el' kl'
    linarith only [e.1, e.2, e'.1, e'.2, et'.1, et'.2, eq'.1, eq'.2, el'.1, el'.2, kl'.1, kl'.2,
      show 2 * (131 : ℝ) / 10 ^ 14 + 4 * (90 / 10 ^ 15) + 1 / 2 ^ 42 ≤ 1 / 2 ^ 38 by norm_num]
  · rw [vb'] at eh'
    rw [abs_le] at e e' et' eq' eh' kh'
    linarith only [e.1, e.2, e'.1, e'.2, et'.1, et'.2, eq'.1, eq'.2, eh'.1, eh'.2, kh'.1, kh'.2,
      show 2 * (131 : ℝ) / 10 ^ 14 + 4 * (90 / 10 ^ 15) + 1 / 2 ^ 42 ≤ 1 / 2 ^ 38 by norm_num]

/-- **The middle** `t + q`, without the bracket. -/
theorem df_mid (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v w : Binary64}
    (fv : Fin64 v) (v1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (v2 : val v < (2 : ℝ) ^ (129 : ℤ))
    (fw : Fin64 w) (w1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val w) (w2 : val w < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (add64M m (dfT m W v w) (dfQ m W v w)) ∧
      |val (add64M m (dfT m W v w) (dfQ m W v w)) -
        (lam * Real.log (val v) - lam * Real.log (val w))| ≤ 29 / 10 ^ 13 := by
  obtain ⟨fT, bT, fp, bp, e⟩ := lk_parts m h fv v1 v2
  obtain ⟨fT', bT', fp', bp', e'⟩ := lk_parts m h fw w1 w2
  have big : ∀ {z : ℝ}, |z| ≤ 1000 → |z| ≤ 2 ^ (1023 : ℤ) := fun hz =>
    hz.trans ((by norm_num : (1000 : ℝ) ≤ 2 ^ (10 : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have k : ∀ {r z B : ℝ}, |r - z| ≤ 2 * u * |z| + 2 * η → |z| ≤ B → B ≤ 400 →
      |r - z| ≤ 90 / 10 ^ 15 := fun h1 h2 h3 => (rnd_le h1 (h2.trans h3)).trans (by norm_num)
  have b1 := (abs_sub (val (lkTM m W (bits64 v))) (val (lkTM m W (bits64 w)))).trans
    (add_le_add bT bT')
  have b2 := (abs_sub (val (lkPM m W (dfW m W (bits64 v))))
    (val (lkPM m W (dfW m W (bits64 w))))).trans (add_le_add bp bp')
  obtain ⟨ft, et⟩ := subM_err m fT fT' (big (b1.trans (by norm_num)))
  obtain ⟨fq, eq⟩ := subM_err m fp fp' (big (b2.trans (by norm_num)))
  have et' : |val (dfT m W v w) - (val (lkTM m W (bits64 v)) - val (lkTM m W (bits64 w)))| ≤
    90 / 10 ^ 15 := k et b1 (by norm_num)
  have eq' : |val (dfQ m W v w) - (val (lkPM m W (dfW m W (bits64 v))) -
    val (lkPM m W (dfW m W (bits64 w))))| ≤ 90 / 10 ^ 15 := k eq b2 (by norm_num)
  have at' : |val (dfT m W v w)| ≤ 341 := (abs_le_of_sub et').trans (by linarith only [b1])
  have aq' : |val (dfQ m W v w)| ≤ 1 := (abs_le_of_sub eq').trans (by linarith only [b2])
  have b5 := (abs_add_le _ _).trans (add_le_add at' aq')
  obtain ⟨gl, kl, -⟩ := rm_add m ft fq at' aq' (by norm_num)
  have kl' : |val (add64M m (dfT m W v w) (dfQ m W v w)) - (val (dfT m W v w) + val (dfQ m W v w))| ≤
    90 / 10 ^ 15 := k kl b5 (by norm_num)
  refine ⟨gl, ?_⟩
  rw [abs_le] at e e' et' eq' kl' ⊢
  constructor <;> linarith only [e.1, e.2, e'.1, e'.2, et'.1, et'.2, eq'.1, eq'.2, kl'.1, kl'.2,
    show 2 * (131 : ℝ) / 10 ^ 14 + 3 * (90 / 10 ^ 15) ≤ 29 / 10 ^ 13 by norm_num]

/-- **The rounding** of `g = λ·log v - λ·log w` where the ends do not round apart. -/
theorem df_isRound (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v w : Binary64} {g : ℝ}
    (fv : Fin64 v) (v1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (v2 : val v < (2 : ℝ) ^ (129 : ℤ))
    (fw : Fin64 w) (w1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val w) (w2 : val w < (2 : ℝ) ^ (129 : ℤ))
    (hg : g = lam * Real.log (val v) - lam * Real.log (val w))
    (ht : ¬ rndM m (dfLo m W v w) < rndM m (dfHi m W v w)) :
    F32.IsRound m g (rndM m (dfLo m W v w)) := by
  obtain ⟨fl, fh, bl, bh, lo, hi⟩ := df_spec m h fv v1 v2 fw w1 w2
  rw [← hg] at lo hi
  have b127 : (400 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 43 := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num)
  refine isRound_of_bracket m fl fh (by linarith only [lo, show (0 : ℝ) < 1 / 2 ^ 42 by norm_num])
    (by linarith only [hi, show (0 : ℝ) < 1 / 2 ^ 42 by norm_num]) (bl.trans b127) (bh.trans b127) ?_ ht
  generalize (2 : ℝ) ^ (-149 : ℤ) = ε at p149 ⊢
  have e : (1 : ℝ) / 2 ^ 42 = 2 * (1 / 2 ^ 43) := by norm_num
  rcases le_total g 0 with hc | hc
  · left; linarith only [hc, lo, p149, e, show (0 : ℝ) < 1 / 2 ^ 43 by norm_num]
  · right; linarith only [hc, hi, p149, e, show (0 : ℝ) < 1 / 2 ^ 43 by norm_num]

end Mathri.Asinh.Tab
