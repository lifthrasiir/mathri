/-
**The low side** (`lowK_ok`): `I_x(a, c)` for `a, c ≥ 8` up to the mean, by the uniform form near it and by fraction 2 elsewhere, within `6.985·2^-53` of
the value and of what is left to 1 (`LowRes`).
-/
module

public import Mathri.Special.BetaincReg.F64.Head
public import Mathri.Special.BetaincReg.F64.Low3
public import Mathri.Special.BetaincReg.F64.Low4
public import Mathri.Special.BetaincReg.F64.LowR
public import Mathri.Special.BetaincReg.F64.Frac2S
import Mathri.Special.BetaincReg.F64.LowS
import Mathri.Special.BetaincReg.F64.LowN
import Mathri.Special.BetaincReg.F64.LowMean
import Mathri.Special.BetaincReg.F64.Chern
import Mathri.Special.BetaincReg.F64.PhiL
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics Mathri.Special.BetaincReg

set_option exponentiation.threshold 2000

/-- The uniform form is taken. -/
def lowT (a c w : Binary64) : Bool :=
  !decide (a < d64 0x4040000000000000) && !decide (c < d64 0x4040000000000000) && !decide (w < d64 0xbfc3126e978d4fdf) &&
    !decide (d64 0x402bcccccccccccd * ldC a c < d64 0x4000000000000000 * w * w)

/-- The low side: the value and the word of its power of 2. -/
noncomputable def lowK (b : Bool) (a c e f f1 g1 : Binary64) (x y d : Pair) : Pair × BitVec 64 :=
  let r := t2s (a * e) (c * e)
  let ds := pSc d e
  if lx1 (a * e) (c * e) d.1 ds.1 || lx2 (pMul b r (lowXs x f1)).1 (a * e * f1) then ((d64 0, d64 0), 2048) else
  let E := loE b d ds a (a * e) c (c * e) (loO b r (lowXs x f1) (a * e * f1))
  if d64 0x4092c00000000000 < E.1 then ((d64 0, d64 0), 2048) else
  if lowT a c (ldW (a * e) (c * e) x y ds) then lowS b E a c (a * e) (c * e) x y ds r else
  frRow b E (lfDl b a c e r) (lfG b a c e f1 r) (lfI a c d.1)
    (f2Q b (lfC a c e f x y d) (lfK b a c e f1 g1 x y d) (f2DL b (lfC a c e f x y d)).1 (f2DL b (lfC a c e f x y d)).2)

/-- The value `U ≤ 0.56` from a pair and the word of a power of 2. -/
def LowRes (r : Pair × BitVec 64) (U : ℝ) : Prop :=
  ∃ K : ℤ, (r.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1010 ∧ Fin64 r.1.1 ∧ Fin64 r.1.2 ∧ |val r.1.2| ≤ |val r.1.1| / 2 ^ 50 ∧ Hb K (val r.1.1) ∧
    U ≤ 56 / 100 ∧ |(val r.1.1 + val r.1.2) * 2 ^ K - U| ≤ 6985 / 1000 / 2 ^ 53 * U + 1 / 2 ^ 1480 ∧
      |(val r.1.1 + val r.1.2) * 2 ^ K - U| ≤ 6985 / 1000 / 2 ^ 53 * (1 - U) + 1 / 2 ^ 1480

private theorem res_of {r : Pair × BitVec 64} {U κ : ℝ} {K : ℤ} (h : Da (κ / 2 ^ 53 * (U / 2 ^ K)) r.1 (U / 2 ^ K)) (k1 : (r.2.toNat : ℤ) = K + 2048) (k2 : -1902 ≤ K)
    (k3 : K ≤ 1010) (U0 : 0 ≤ U) (U1 : U ≤ 56 / 100) (h1 : κ ≤ 6985 / 1000) (h2 : κ * U ≤ 6985 / 1000 * (1 - U)) (hs : U / 2 ^ K ≤ 2 ^ 27) (hl : 1 / 2 ^ 890 ≤ U / 2 ^ K) : LowRes r U := by
  have K0 : (0 : ℝ) < 2 ^ K := by positivity
  have V0 : 0 ≤ U / 2 ^ K := by positivity
  have e : |(val r.1.1 + val r.1.2) * 2 ^ K - U| ≤ κ / 2 ^ 53 * U := by
    have := mul_le_mul_of_nonneg_right h.err K0.le
    rw [← abs_of_pos K0, ← abs_mul, abs_of_pos K0, sub_mul, div_mul_cancel₀ _ K0.ne', mul_assoc, div_mul_cancel₀ _ K0.ne'] at this
    exact this
  have z : (0 : ℝ) ≤ 1 / 2 ^ 1480 := by positivity
  refine ⟨K, k1, k2, k3, h.fh, h.fl, h.sh, ?_, U1, e.trans ?_, e.trans ?_⟩
  · refine h.hb ?_ (by rwa [abs_of_nonneg V0]) (by rw [abs_of_nonneg V0]; exact hs.trans (by norm_num)) K
    rw [abs_of_nonneg V0]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)) V0
  · have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) U0
    linarith only [this, z]
  · have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 53)
    refine le_trans (le_of_eq (by ring)) (this.trans ?_)
    linarith only [z]

private theorem res_zero {U : ℝ} (U0 : 0 ≤ U) (h : U ≤ 1 / 2 ^ 1480) : LowRes ((d64 0, d64 0), 2048) U := by
  have z := d64_zero.2
  have s : (1 : ℝ) / 2 ^ 1480 ≤ 1 / 100 := by norm_num
  have q : |((val (d64 0) + val (d64 0)) * 2 ^ (0 : ℤ) - U)| = U := by rw [z, add_zero, zero_mul, zero_sub, abs_neg, abs_of_nonneg U0]
  refine ⟨0, rfl, by norm_num, by norm_num, d64_zero.1, d64_zero.1, ?_, ?_, by linarith only [h, s], ?_, ?_⟩
  · show |val (d64 0)| ≤ |val (d64 0)| / _; rw [z, abs_zero, zero_div]
  · exact hb_zero z
  · exact (le_of_eq q).trans (h.trans (le_add_of_nonneg_left (by positivity)))
  · exact (le_of_eq q).trans (h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith only [h, s]))))

variable {a c e f f1 g1 : Binary64} {x y d : Pair} {s X D D0 D1 Z B : ℝ} {m : ℕ}

theorem LowPre.d1 (h : LowPre a c e f1 x y d s X D m) : D ≤ 1 / 2 ^ 106 := by
  rcases h.hd with ⟨D0, hd, nd, e0⟩ | g
  · have e := hd.err
    rw [zero_div, zero_mul] at e
    have e' : val d.1 + val d.2 = D0 := by have := abs_nonpos_iff.1 e; linarith only [this]
    have sh := (abs_le.1 hd.sh).2
    rw [abs_of_nonpos h.neg] at sh
    have n : D0 ≤ 0 := by rw [← e']; norm_num at sh; linarith only [sh, h.neg]
    have q := (abs_le.1 e0).1
    by_contra! c
    have D0' : 0 < D := lt_trans (by positivity) c
    rw [abs_of_pos D0'] at q
    norm_num at q c; linarith only [q, c, n]
  · have l2 := h.l2
    have n := h.neg
    have l1 : 1 ≤ -val d.1 := by
      by_contra! q
      have a0 := h.a0
      norm_num at g; nlinarith only [g, q, n, a0]
    norm_num at l2 ⊢; linarith only [l2, l1]

/-- Where the program returns 0. -/
private theorem out_ok (h : LowPre a c e f1 x y d s X D m) (hP : 1190 ≤ lPhi (val a) (val c) D) : betainc (val a) (val c) X ≤ 1 / 2 ^ 1480 := by
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) h.xl
  have D0' : D ≤ 0 := by
    by_contra! g
    have k := (le_abs_self _).trans (phi_small h.a0 h.c0 (by rw [abs_of_pos g]; exact h.d1))
    have := hP.trans k
    norm_num at this
  have := h.hD
  rw [this] at hP
  exact inc_far (by linarith only [h.a0]) (by linarith only [h.c0]) x0 (by linarith only [this, D0']) hP

private theorem lowT_iff {w : Binary64} (fa : Fin64 a) (fc : Fin64 c) : lowT a c w = true ↔ 32 ≤ val a ∧ 32 ≤ val c ∧ ltT (ldC a c) w := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4040000000000000) (q := 32) (by decide +kernel)
  have v : val (d64 0x4040000000000000) = 32 := by have q : val (d64 0x4040000000000000) = _ := v; rw [q]; norm_num
  unfold lowT ltT
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, lt_iff fa f, lt_iff fc f, v, not_lt, and_assoc]

/-- The hypothesis of the fraction. -/
private theorem in_ok (h : LowIn a c (a * e) (c * e) x y d (pSc d e) (t2s (a * e) (c * e)) s X D D0 D1) (g : LfX (val a) (val c) X D Z B) (Db : |D| ≤ 2 ^ 519)
    (t : lowT a c (ldW (a * e) (c * e) x y (pSc d e)) = false) : ∃ w, F2In (val a) (val c) Z w := by
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have z0 := g.z0
  have z1 := sub_pos.2 g.z1
  have cZ : 0 < val c * Z := mul_pos cp z0
  have aZ : 0 < val a * (1 - Z) := mul_pos ap z1
  have hB := g.hB
  refine ⟨B / (val c * Z + val a * (1 - Z)), h.a0, h.c0, z0, g.z1, ?_, div_nonpos_of_nonpos_of_nonneg g.B0 (by positivity), ?_⟩
  · rw [div_mul_cancel₀ _ (by positivity)]; rw [hB]; ring
  by_cases a32 : val a < 32
  · exact .inl a32
  by_cases c32 : val c < 32
  · exact .inr (.inl c32)
  right; right
  have t : ¬ltT (ldC a c) (ldW (a * e) (c * e) x y (pSc d e)) := fun q => by
    rw [(lowT_iff h.fa h.fc).2 ⟨not_lt.1 a32, not_lt.1 c32, q⟩] at t; exact absurd t (by decide)
  obtain ⟨Yp, fw, ew⟩ := ldW_ok h.fas h.fcs h.vas h.vcs h.s0 h.a0 h.c0 h.a1 h.c1 h.hx h.nx h.hy h.ny h.x0 h.x1 h.hds h.nds h.e1
    (Db.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨fC, eC⟩ := ldC_ok h.fa h.fc h.a0 h.c0
  have Cp := c_pos ap cp
  have C1 : uc (val a) (val c) ≤ 1 / 4 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h.a0
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h.c0
    unfold uc; linarith only [h1, h2]
  have C0 : 1 / 2 ^ 1024 ≤ uc (val a) (val c) := by
    have := one_div_le_one_div_of_le ap (val_le_1024 h.fa)
    have : 0 < 1 / val c := by positivity
    unfold uc; linarith
  have x0 := h.x0
  have x1 := sub_pos.2 h.x1
  have cX : 0 < val c * X := mul_pos cp x0
  have aX : 0 < val a * (1 - X) := mul_pos ap x1
  have hD : D = val c * X - val a * (1 - X) := by rw [h.hD]; ring
  have w1 : |D / (val c * X + val a * (1 - X))| ≤ 1 := by
    rw [abs_div, abs_of_pos Yp, div_le_one Yp, hD, abs_le]; constructor <;> linarith only [cX, aX]
  have k := ltT_no fC fw eC C0 C1 (ew.trans (by
    have e74 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1074 := by norm_num
    generalize (1 : ℝ) / 2 ^ 1075 = q at *
    norm_num at Cp ⊢; linarith only [Cp, e74])) w1 t
  rcases g.hs with ⟨e1, e2⟩ | ⟨-, e2⟩
  · rw [e1, e2]; exact k
  · -- just above the mean the test holds
    exfalso
    obtain ⟨p1, -, -⟩ := h.pos
    have w0 : 0 ≤ D / (val c * X + val a * (1 - X)) := div_nonneg e2.le Yp.le
    have iY : 1 / (val c * X + val a * (1 - X)) ≤ uc (val a) (val c) := by
      unfold uc
      rw [div_le_iff₀ Yp, show (1 / val a + 1 / val c) * (val c * X + val a * (1 - X)) =
        X + (1 - X) + 1 / val a * (val c * X) + 1 / val c * (val a * (1 - X)) by field_simp; ring]
      have := mul_pos (one_div_pos.2 ap) cX
      have := mul_pos (one_div_pos.2 cp) aX
      linarith
    have hC := mul_le_mul p1 iY (by positivity) (by positivity)
    rw [mul_one_div] at hC
    rcases k with k | k
    · linarith only [k, w0]
    · have m := mul_le_mul hC (hC.trans (show _ ≤ (1 : ℝ) by norm_num; linarith only [C1])) w0 (by positivity)
      rw [← sq] at m
      norm_num at m k; linarith only [m, k, Cp]

/-- **The low side.** -/
theorem lowK_ok (b : Bool) (h : LowPre a c e f1 x y d s X D m) (ff : Fin64 f) (vf : val f = 2 ^ (2 * m)) (fg : Fin64 g1) (vg : val g1 = 1 / 2 ^ m) :
    LowRes (lowK b a c e f f1 g1 x y d) (betainc (val a) (val c) X) := by
  have ap : 0 < val a := by linarith only [h.a0]
  have cp : 0 < val c := by linarith only [h.c0]
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) h.xl
  have U0 := betainc_nonneg ap cp x0.le h.x1.le
  have T := h.tests b
  unfold lowK
  by_cases t : (lx1 (a * e) (c * e) d.1 (pSc d e).1 || lx2 (pMul b (t2s (a * e) (c * e)) (lowXs x f1)).1 (a * e * f1)) = true
  · rw [ite_eq_left t]; exact res_zero U0 (out_ok h (by have := T.1 t; linarith only [this]))
  rw [ite_eq_right t]
  rw [Bool.not_eq_true] at t
  obtain ⟨⟨D0, D1, In⟩, nd, sq, hT, hr, hE⟩ := h.inn b t
  obtain ⟨p1, p2, p3⟩ := In.pos
  obtain ⟨P0, q1, q2⟩ := loE_test h.a0 h.c0 p2 p1 hE
  generalize loE b d (pSc d e) a (a * e) c (c * e) (loO b (t2s (a * e) (c * e)) (lowXs x f1) (a * e * f1)) = E at *
  obtain ⟨f12, v12⟩ := of_decodes (w := 0x4092c00000000000) (q := 1200) (by decide +kernel)
  have v12 : val (d64 0x4092c00000000000) = 1200 := by have q : val (d64 0x4092c00000000000) = _ := v12; rw [q]; norm_num
  by_cases k : d64 0x4092c00000000000 < E.1
  · rw [ite_eq_left k]
    rw [lt_iff f12 hE.fh, v12] at k
    exact res_zero U0 (out_ok h (q1 k))
  rw [ite_eq_right k]
  rw [lt_iff f12 hE.fh, v12, not_lt] at k
  have hP := q2 k
  have Db : |D| ≤ 2 ^ 519 := by
    have m1 := min_le_left (val a) (val c + |D|)
    have := val_le_1024 h.fa
    refine abs_le_of_sq_le_sq' (a := |D|) (b := 2 ^ 519) ?_ (by positivity) |>.2
    rw [sq_abs]
    refine sq.trans (le_trans (b := 2602 * 2 ^ 1024 + 2) (by linarith) (by norm_num))
  by_cases t2 : lowT a c (ldW (a * e) (c * e) x y (pSc d e)) = true
  · rw [ite_eq_left t2]
    obtain ⟨a32, c32, t2⟩ := (lowT_iff h.fa h.fc).1 t2
    obtain ⟨K, k1, k2, k3, k4, k5, k6⟩ := lowS_spec b In a32 c32 hP t2 hE
    refine res_of k5 k1 (by omega) (by omega) U0 (k4.trans (by norm_num)) ?_ ?_ ?_ k6
    · split_ifs <;> norm_num
    · split_ifs with q
      · linarith only [k4]
      · rw [not_lt] at q; norm_num at q ⊢; linarith only [q]
    · rw [div_le_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (-26 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) k2
      norm_num at this ⊢; linarith only [this, k4]
  · rw [ite_eq_right t2]
    rw [Bool.not_eq_true] at t2
    obtain ⟨Z, B, g⟩ := lfx_ex h.a0 h.c0 x0 h.x1 h.hD p1
    obtain ⟨w, H⟩ := in_ok In g Db t2
    have g1' := abs_le.1 g.hP
    have hP' : lPhi (val a) (val c) B ≤ 1251 := by norm_num at g1'; linarith only [g1'.1, hP]
    obtain ⟨lo, lo2⟩ := g.lo h.a0 h.c0 hP'
    obtain ⟨F, S1, S2⟩ := lf_ok b h In nd g H sq hT hr lo lo2 ff vf fg vg
    obtain ⟨fd, dd, dl⟩ := lfDl_ok b h
    have hs := lfG_ok b h
    have b1 := g.B0
    have hB := g.hB
    -- the exponent
    have hE' : Da (16 / 100 / 2 ^ 53) E (lPhi (val a) (val c) ((val a + val c) * Z - val a)) := by
      rw [← hB]
      refine Da.mono (Da.to hE g.hP) ?_
      have u : |D / val a| + |(-D / val c)| ≤ 1300 := by
        have u1 : -1 < D / val a := by rw [lt_div_iff₀ ap]; linarith only [p2]
        have u2 : D / val a ≤ 1 := by rw [div_le_one ap]; norm_num at p1; linarith only [p1, h.a0]
        have v1 : -(1 / 2) ≤ -D / val c := by rw [le_div_iff₀ cp]; norm_num at p1; linarith only [p1, h.c0]
        have q1 := mul_nonneg ap.le (psi_lo u1).1
        obtain ⟨w1, -, w3⟩ := psi_lo (U := -D / val c) (by linarith only [v1])
        have a1 : |D / val a| ≤ 1 := abs_le.2 ⟨u1.le, u2⟩
        have a2 : |(-D / val c)| ≤ 1252 := by
          rcases le_total (-D / val c) 2 with g | g
          · rw [abs_le]; constructor <;> linarith only [g, v1]
          · rw [abs_of_nonneg (by linarith only [g])]
            have w := w3 (by linarith only [g])
            have z : -D / val c / 8 ≤ (-D / val c) ^ 2 / (2 * (1 + -D / val c)) := by
              rw [le_div_iff₀ (by linarith only [g])]; nlinarith only [g]
            have := mul_le_mul_of_nonneg_right h.c0 w1
            unfold lPhi at hP; linarith only [w, z, this, q1, hP]
        linarith only [a1, a2]
      norm_num; linarith only [u, hP]
    have P1 : 0 ≤ lPhi (val a) (val c) B ∧ lPhi (val a) (val c) B ≤ 1250 := by
      rcases g.hs with ⟨e1, -⟩ | ⟨e1, -⟩
      · rw [e1]; exact ⟨P0, hP⟩
      · rw [e1]; unfold lPhi; simp
    rw [hB] at P1
    obtain ⟨K, k1, k2, k3, k4, k5, k6, k7⟩ := frRow_ok b F hE' P1.1 P1.2 fd dd dl hs S1 S2
    have K0 : (0 : ℝ) < 2 ^ K := by positivity
    have V0 := betainc_nonneg ap cp g.z0.le g.z1.le
    -- from the stand-in to `x`
    have N : betainc (val a) (val c) Z ≤ betainc (val a) (val c) X ∧ betainc (val a) (val c) X - betainc (val a) (val c) Z ≤ 1 / 2 ^ 100 * betainc (val a) (val c) Z := by
      rcases g.hs with ⟨-, e2⟩ | ⟨e1, e2⟩
      · rw [e2, sub_self]; exact ⟨le_rfl, by positivity⟩
      · have : Z = val a / (val a + val c) := by rw [eq_div_iff (by positivity)]; linarith only [hB, e1]
        obtain ⟨m1, m2, m3⟩ := mean_near h.a0 h.c0 x0 h.x1 h.hD e2.le p1
        rw [this]; exact ⟨m1, by norm_num at m2 ⊢; linarith only [m2, m3]⟩
    have n : |betainc (val a) (val c) Z / 2 ^ K - betainc (val a) (val c) X / 2 ^ K| ≤ 1 / 2 ^ 100 * (betainc (val a) (val c) X / 2 ^ K) := by
      rw [← sub_div, abs_div, abs_of_pos K0, ← mul_div_assoc, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 N.1)]
      exact div_le_div_of_nonneg_right (N.2.trans (mul_le_mul_of_nonneg_left N.1 (by positivity))) K0.le
    have d := Da.to k5 n
    have le1 := div_le_div_of_nonneg_right N.1 K0.le
    have le2 : betainc (val a) (val c) X / 2 ^ K ≤ 2 ^ 11 := by
      have := div_le_div_of_nonneg_right N.2 K0.le
      rw [sub_div, mul_div_assoc] at this
      norm_num at this k6 ⊢; linarith only [this, k6]
    have fv : 0 ≤ f2V (val a) (val c) ∧ f2V (val a) (val c) ≤ 527 / 100 := by unfold f2V; split_ifs <;> norm_num
    refine res_of (κ := f2V (val a) (val c) + 1546 / 1000) (d.mono ?_) k1 (by omega) (by omega) U0 ?_ ?_ ?_ (le2.trans (by norm_num)) (k7.trans le1)
    · have J0 : 0 ≤ betainc (val a) (val c) Z / 2 ^ K := by positivity
      have := mul_le_mul_of_nonneg_left le1 (show 0 ≤ (f2V (val a) (val c) + 1545 / 1000) / 2 ^ 53 by have := fv.1; positivity)
      rw [show (f2V (val a) (val c) + 1546 / 1000) / 2 ^ 53 = (f2V (val a) (val c) + 1545 / 1000) / 2 ^ 53 + 1 / 1000 / 2 ^ 53 by ring, add_mul]
      refine add_le_add this (mul_le_mul_of_nonneg_right (by norm_num) (J0.trans le1))
    · have : betainc (val a) (val c) Z ≤ 55 / 100 := k4.trans (by split_ifs <;> norm_num)
      have := N.2; norm_num at this ⊢; linarith
    · linarith only [fv.2]
    · have n2 := N.2
      unfold f2V
      split_ifs at k4 ⊢ <;> norm_num at n2 k4 ⊢ <;> linarith only [n2, k4]

end Mathri.Special.BetaincReg.F64
