/-
Temme's form in each cell of `a` (`tem_fac`, `temBig_fac`): the certificates of the forward function give the errors of `S`, `tem_key` the rest.
-/
module

public import Mathri.Special.GammaIncInv.F64.Fac
public import Mathri.Special.GammaInc.F64.Fn
import Mathri.Special.GammaInc.TemBud
import Mathri.Special.GammaInc.Top
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open FloatLib.Numerics Mathri.Real Cheb

set_option exponentiation.threshold 2000

/-- The factor by Temme's form. -/
def temR (b : Bool) (T : TemProg) (sg a ia x E El : Binary64) : Binary64 × Binary64 :=
  let S := T.S b a ia x
  let g := gPair b a ia (ExecFloat.Binary.sqrt a)
  temSum b sg (rAll b E El).1 (rAll b E El).2 S.1 S.2 g.1 g.2

theorem W_le' {E El : Binary64} {W : ℝ} (H : ENear E El W) (hE : val E ≤ 760) : W ≤ 761 := by
  have := (abs_le.1 H.hi).1
  by_contra h
  have n := mul_le_mul_of_nonneg_left (not_le.1 h).le (by norm_num : (0 : ℝ) ≤ 1 - 101 / 100 * (1 / 2 ^ 53))
  have m : (760 : ℝ) < (1 - 101 / 100 * (1 / 2 ^ 53)) * 761 := by norm_num
  linarith only [this, n, m, hE]

theorem phi_quarter {l : ℝ} (h : 1 / 4 ≤ l) (h1 : l ≤ 1) : phi l ≤ 9 / 5 := by
  have k := Real.log_le_log (by norm_num) h
  rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at k
  push_cast at k
  unfold phi; linarith only [k, Real.log_two_lt_d9, h1]

theorem phi_four {l : ℝ} (h : 1 ≤ l) (h4 : l ≤ 4) : phi l ≤ 9 / 5 := by
  refine (phi_le h).trans ((div_le_iff₀ (by linarith only [h])).2 ?_)
  have := mul_nonneg (by linarith only [h] : 0 ≤ l - 1) (by linarith only [h4] : 0 ≤ 4 - l); linarith only [this, h, h4]

/-- What the certificate of the side of `x` gives: `S` within `η`. -/
structure SNear (b : Bool) (T : TemProg) (C : AC) (t : ℝ) (a ia x : Binary64) (U η : ℝ) : Prop where
  hU : U = -(C.S t (val x / val a) / √(2 * Real.pi))
  U1 : 87 / 1000 ≤ U
  U2 : U ≤ 1784 / 10000
  hS : PNear (T.S b a ia x).1 (T.S b a ia x).2 (-U) (η / 2 ^ 53)
  η0 : 0 ≤ η
  hη : η ≤ 5048 / 10000 ∨ η ≤ 5142 / 10000 ∧ 2 ≤ val a

variable {T : TemProg} {C : AC} {t U η : ℝ}

theorem tem_left (b : Bool) {sg a ia x E El : Binary64} (S : SNear b T C t a ia x U η) (fa : Fin64 a) (fi : Fin64 ia) (fs : Fin64 sg) (hs : val sg = -1) (a1 : 1 ≤ val a)
    (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 4 ≤ val x) (x2 : val x ≤ val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 760)
    (hT : |erfc √(val a * phi (val x / val a)) / 2 - ee (val a) (val x / val a) * C.S t (val x / val a) - igamma (val a) (val x)| ≤ 1 / 2 ^ 60 * igamma (val a) (val x)) :
    Fac false (val a) (val x) E El (temR b T sg a ia x E El).1 (temR b T sg a ia x E El).2 := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  have ex : val a * (val x / val a) = val x := by field_simp
  have l1 : val x / val a ≤ 1 := (div_le_one a0).2 x2
  have es : ee (val a) (val x / val a) * C.S t (val x / val a) = -(Real.exp (-(val a * phi (val x / val a))) * (U * (1 / √(val a)))) := by
    rw [ee_split a0, S.hU]; ring
  have gl := gP_low a1 (div_pos x0 a0) l1
  rw [ex] at gl
  refine tem_key b false fa fi a1 a2 hi x0 fs hs HE hW ((W_le' HE hE).trans (by norm_num)) (phi_quarter (by rw [le_div_iff₀ a0]; linarith only [x1]) l1) S.hS S.η0 S.hη S.U1 S.U2 ?_ ?_
  · rw [hs]; rw [es] at hT
    refine le_trans (le_of_eq ?_) hT
    unfold pqR; simp only [Bool.false_eq_true, ite_false]; congr 1; ring
  · unfold pqR; simp only [Bool.false_eq_true, ite_false]
    have := mul_pos (Real.exp_pos (val a * phi (val x / val a))) (igamma_pos a0 x0)
    linarith only [gl, this]

theorem tem_right (b : Bool) {sg a ia x E El : Binary64} (S : SNear b T C t a ia x U η) (fa : Fin64 a) (fi : Fin64 ia) (fs : Fin64 sg) (hs : val sg = 1) (a1 : 1 ≤ val a)
    (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 760)
    (hT : |erfc √(val a * phi (val x / val a)) / 2 + ee (val a) (val x / val a) * C.S t (val x / val a) - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * igammac (val a) (val x)) :
    Fac true (val a) (val x) E El (temR b T sg a ia x E El).1 (temR b T sg a ia x E El).2 := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  have ex : val a * (val x / val a) = val x := by field_simp
  have l1 : 1 ≤ val x / val a := (one_le_div a0).2 x1
  have l4 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  have es : ee (val a) (val x / val a) * C.S t (val x / val a) = -(Real.exp (-(val a * phi (val x / val a))) * (U * (1 / √(val a)))) := by
    rw [ee_split a0, S.hU]; ring
  have gl := (g_le a1 l1).1
  unfold gQ at gl
  rw [ex] at gl
  refine tem_key b true fa fi a1 a2 hi x0 fs hs HE hW ((W_le' HE hE).trans (by norm_num)) (phi_four l1 l4) S.hS S.η0 S.hη S.U1 S.U2 ?_ ?_
  · rw [hs]; rw [es] at hT
    refine le_trans (le_of_eq ?_) hT
    unfold pqR; simp only [ite_true]; congr 1; ring
  · unfold pqR; simp only [ite_true]
    have P := mul_pos (Real.exp_pos (val a * phi (val x / val a))) (igammac_pos a0 x0.le)
    have := mul_le_mul_of_nonneg_right l4 P.le
    linarith only [gl, this, P]

variable {B : Sb} {Yl Ym Yf f hl hm hf u : ℕ}

private theorem eta {h : ℕ} {a : ℝ} (n : h ≤ 5048 ∨ h ≤ 5142 ∧ 2 ≤ a) : (h : ℝ) / 10000 ≤ 5048 / 10000 ∨ (h : ℝ) / 10000 ≤ 5142 / 10000 ∧ 2 ≤ a := by
  rcases n with n | ⟨n, k⟩
  · have : (h : ℝ) ≤ 5048 := by exact_mod_cast n
    exact .inl (by linarith only [this])
  · have : (h : ℝ) ≤ 5142 := by exact_mod_cast n
    exact .inr ⟨by linarith only [this], k⟩

theorem sNear_left (b : Bool) {a ia x : Binary64} (H : T.At C B Yl Ym Yf f hl hm hf u (val a) t) (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 4 ≤ val x) (x2 : val x ≤ val a) (hu : u ≤ 1784) (n : hl ≤ 5048 ∨ hl ≤ 5142 ∧ 2 ≤ val a)
    (hz : |wz C.α C.β C.N (val x / val a)| ≤ 2) (hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k))
    (y1 : |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Yl) : ∃ U η, SNear b T C t a ia x U η := by
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  obtain ⟨f2, e2, g2⟩ := yArg_left fa fx H.fk a1 a2 x1 x2
  obtain ⟨U, hU, U1, U2, hS⟩ := (H.certL b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y1) (by rw [hy]; exact e2) g2
  have hu' : (u : ℝ) ≤ 1784 := by exact_mod_cast hu
  exact ⟨U, _, hU, U1, by linarith only [U2, hu'], hS, by positivity, eta n⟩

theorem sNear_right (b : Bool) {a ia x : Binary64} (H : T.At C B Yl Ym Yf f hl hm hf u (val a) t) (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a ≤ val x) (x2 : val x ≤ 4 * val a) (hu : u ≤ 1784) (n : hm ≤ 5048 ∨ hm ≤ 5142 ∧ 2 ≤ val a)
    (n' : hf ≤ 5048 ∨ hf ≤ 5142 ∧ 2 ≤ val a)
    (hz : |wz C.α C.β C.N (val x / val a)| ≤ 2) (hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k))
    (y1 : val x / val a ≤ 301 / 100 → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Ym)
    (y2 : 301 / 100 ≤ val x / val a → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Yf) : ∃ U η, SNear b T C t a ia x U η := by
  have a0 : 0 < val a := by linarith only [a1]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  have hu' : (u : ℝ) ≤ 1784 := by exact_mod_cast hu
  rcases le_total (val x / val a) (301 / 100) with h | h
  · obtain ⟨f2, e2, g2⟩ := yArg_mid fa fx H.fk a1 a2 x1 ((div_le_iff₀ a0).1 h)
    obtain ⟨U, hU, U1, U2, hS⟩ := (H.certM b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y1 h) (by rw [hy]; exact e2) g2
    exact ⟨U, _, hU, U1, by linarith only [U2, hu'], hS, by positivity, eta n⟩
  · obtain ⟨f2, e2, g2⟩ := yArg_far fa fx H.fk a1 a2 ((le_div_iff₀ a0).1 h) x2
    obtain ⟨U, hU, U1, U2, hS⟩ := (H.certF b).near H.ht hz f1 f2 (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) (by rw [hy]; exact y2 h) (by rw [hy]; exact e2) g2
    exact ⟨U, _, hU, U1, by linarith only [U2, hu'], hS, by positivity, eta n'⟩

/-- `P` for `x ≤ a` and `Q` for `x ≥ a`. -/
def TemF (b : Bool) (T : TemProg) (sg a ia x E El : Binary64) : Prop :=
  (val a ≤ val x → val sg = 1 → Fac true (val a) (val x) E El (temR b T sg a ia x E El).1 (temR b T sg a ia x E El).2) ∧
    (val x ≤ val a → val sg = -1 → Fac false (val a) (val x) E El (temR b T sg a ia x E El).1 (temR b T sg a ia x E El).2)

theorem tem_fac (b : Bool) {C : AC} (HC : C.On) (hC : C.fH = 2 ∧ C.cH = 4 ∧ C.α = 4 ∧ C.β = 7 ∧ C.N = 30) {T : TemProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 1 ∧ B.b = 28 ∧ B.D = 120) (hk : T.k = SL.word 4606056518893174784) {Yl Ym Yf hl hm hf : ℕ} (CL : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yl 25 hl 1606)
    (CM : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Ym (13 + 2) hm 1606) (CF : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yf (6 + 2) hf 1606)
    (hYl : (1 / 3 + 1 / 8 : ℝ) * 2 ^ 256 ≤ Yl) (hYm : (201 / 401 - 1 / 8 : ℝ) * 2 ^ 256 ≤ Ym) (hYf : (475 / 1000 : ℝ) * 2 ^ 256 ≤ Yf) (nm : hm ≤ 5048) (nf : hf ≤ 5048)
    {sg a ia x E El : Binary64} {t : ℝ} (nl : hl ≤ 5048 ∨ hl ≤ 5142 ∧ 2 ≤ val a) (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (a1 : 1 ≤ val a) (a2 : val a ≤ 16)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 2 ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 760) :
    TemF b T sg a ia x E El := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  obtain ⟨k1, k2⟩ : Fin64 T.k ∧ val T.k = 7 / 8 := by
    have := of_decodes (w := 4606056518893174784) (q := 7 / 8) (by decide +kernel)
    rw [hk]; exact ⟨this.1, by rw [show val (SL.word 4606056518893174784) = _ from this.2]; push_cast; norm_num⟩
  have hA : T.At C B Yl Ym Yf 2 hl hm hf 1606 (val a) t := ⟨CL, CM, CF, HS.fσ, HS.fτ, ⟨k1, .inl ⟨k2, rfl⟩⟩, ht, s4, s1, hs⟩
  have l1 : 1 / 2 ≤ val x / val a := by rw [le_div_iff₀ a0]; linarith only [x1]
  have l2 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  have D0 : 0 < val x / val a + 1 := by linarith only [l1]
  have w1 : -(1 / 3) ≤ cw (val x / val a) := by unfold cw; rw [le_div_iff₀ D0]; linarith only [l1]
  have w2 : cw (val x / val a) ≤ 3 / 5 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l2]
  have hz : |wz C.α C.β C.N (val x / val a)| ≤ 2 := by
    rw [hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2]; unfold wz; push_cast; rw [abs_le]; constructor <;> linarith only [w1, w2]
  have hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k) := by
    rw [k2, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hB.1, hB.2.1, hB.2.2]; unfold wz; push_cast; ring
  have bd : ∀ {c : ℝ} {Y : ℕ}, |cw (val x / val a) - 1 / 8| ≤ c → c * 2 ^ 256 ≤ Y → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Y := fun h h' => by
    rw [k2, show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h'
  constructor
  · intro h hs
    have l0 : 1 ≤ val x / val a := (one_le_div a0).2 h
    have w0 : 0 ≤ cw (val x / val a) := by unfold cw; exact div_nonneg (by linarith only [l0]) D0.le
    obtain ⟨U, η, S⟩ := sNear_right b hA fa fi fx a1 (a2.trans (by norm_num)) hi h x2 (by norm_num) (.inl nm) (.inl nf) hz hy
      (fun l3 => bd (c := 201 / 401 - 1 / 8) (by
        have : cw (val x / val a) ≤ 201 / 401 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l3]
        rw [abs_le]; constructor <;> linarith only [this, w0]) hYm)
      (fun _ => bd (c := 475 / 1000) (by rw [abs_le]; constructor <;> linarith only [w2, w0]) hYf)
    exact tem_right b S fa fi fs hs a1 (a2.trans (by norm_num)) hi h x2 HE hW hE (HC.ok.right hI hJ h (by rw [hC.2.1]; push_cast; exact x2))
  · intro h hs
    have w0 : cw (val x / val a) ≤ 0 := by unfold cw; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [(div_le_one a0).2 h]) D0.le
    obtain ⟨U, η, S⟩ := sNear_left b hA fa fi fx a1 (a2.trans (by norm_num)) hi (by linarith only [x1, a0]) h (by norm_num) nl hz hy (bd (c := 1 / 3 + 1 / 8) (by rw [abs_le]; constructor <;> linarith only [w1, w0]) hYl)
    exact tem_left b S fa fi fs hs a1 (a2.trans (by norm_num)) hi (by linarith only [x1, a0]) h HE hW hE (HC.ok.left hI hJ (by rw [hC.1]; push_cast; linarith only [x1]) h)

theorem temBig_fac (b : Bool) {C : AC} (HC : C.On) (hC : C.fH = 4 ∧ C.cH = 4 ∧ C.α = 0 ∧ C.β = 3 ∧ C.N = 10) {T : TemProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 3 ∧ B.D = 10) (hk : T.k = SL.word 4607182418800017408) {Yl Ym Yf hl hm hf : ℕ} (CL : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yl 25 hl 1784)
    (CM : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Ym (13 + 4) hm 1784) (CF : ∀ b, TemCert C (T.os b) T.co (T.i b) (T.j b) B Yf (6 + 4) hf 1784)
    (hYl : (3 / 5 : ℝ) * 2 ^ 256 ≤ Yl) (hYm : (201 / 401 : ℝ) * 2 ^ 256 ≤ Ym) (hYf : (3 / 5 : ℝ) * 2 ^ 256 ≤ Yf) (nl : hl ≤ 5142) (nm : hm ≤ 5048)
    (nf : hf ≤ 5048) {sg a ia x E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg) (a1 : 16 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x1 : val a / 4 ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 760) :
    TemF b T sg a ia x E El := by
  have a0 : 0 < val a := by linarith only [a1]
  have a1' : 1 ≤ val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  obtain ⟨hI, hJ⟩ := HC.near a1' ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  obtain ⟨k1, k2⟩ : Fin64 T.k ∧ val T.k = 1 := by
    have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel)
    rw [hk]; exact ⟨this.1, by rw [show val (SL.word 4607182418800017408) = _ from this.2]; push_cast; norm_num⟩
  have hA : T.At C B Yl Ym Yf 4 hl hm hf 1784 (val a) t := ⟨CL, CM, CF, HS.fσ, HS.fτ, ⟨k1, .inr ⟨k2, rfl⟩⟩, ht, s4, s1, hs⟩
  have l1 : 1 / 4 ≤ val x / val a := by rw [le_div_iff₀ a0]; linarith only [x1]
  have l2 : val x / val a ≤ 4 := (div_le_iff₀ a0).2 x2
  have D0 : 0 < val x / val a + 1 := by linarith only [l1]
  have w1 : -(3 / 5) ≤ cw (val x / val a) := by unfold cw; rw [le_div_iff₀ D0]; linarith only [l1]
  have w2 : cw (val x / val a) ≤ 3 / 5 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l2]
  have hz : |wz C.α C.β C.N (val x / val a)| ≤ 2 := by
    rw [hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2]; unfold wz; push_cast; rw [abs_le]; constructor <;> linarith only [w1, w2]
  have hy : (B.a + B.b * wz C.α C.β C.N (val x / val a)) / B.D = cw (val x / val a) - (1 - val T.k) := by
    rw [k2, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hB.1, hB.2.1, hB.2.2]; unfold wz; push_cast; ring
  have bd : ∀ {c : ℝ} {Y : ℕ}, |cw (val x / val a)| ≤ c → c * 2 ^ 256 ≤ Y → |cw (val x / val a) - (1 - val T.k)| * 2 ^ 256 ≤ Y := fun h h' => by
    rw [k2, sub_self, sub_zero]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h'
  constructor
  · intro h hs
    have l0 : 1 ≤ val x / val a := (one_le_div a0).2 h
    have w0 : 0 ≤ cw (val x / val a) := by unfold cw; exact div_nonneg (by linarith only [l0]) D0.le
    obtain ⟨U, η, S⟩ := sNear_right b hA fa fi fx a1' a2 hi h x2 (by norm_num) (.inl nm) (.inl nf) hz hy
      (fun l3 => bd (c := 201 / 401) (by
        have : cw (val x / val a) ≤ 201 / 401 := by unfold cw; rw [div_le_iff₀ D0]; linarith only [l3]
        rw [abs_le]; constructor <;> linarith only [this, w0]) hYm)
      (fun _ => bd (c := 3 / 5) (by rw [abs_le]; constructor <;> linarith only [w2, w0]) hYf)
    exact tem_right b S fa fi fs hs a1' a2 hi h x2 HE hW hE (HC.ok.right hI hJ h (by rw [hC.2.1]; push_cast; exact x2))
  · intro h hs
    have w0 : cw (val x / val a) ≤ 0 := by unfold cw; exact div_nonpos_of_nonpos_of_nonneg (by linarith only [(div_le_one a0).2 h]) D0.le
    obtain ⟨U, η, S⟩ := sNear_left b hA fa fi fx a1' a2 hi x1 h (by norm_num) (.inr ⟨nl, by linarith only [a1]⟩) hz hy (bd (c := 3 / 5) (by rw [abs_le]; constructor <;> linarith only [w1, w0]) hYl)
    exact tem_left b S fa fi fs hs a1' a2 hi x1 h HE hW hE (HC.ok.left hI hJ (by rw [hC.1]; push_cast; linarith only [x1]) h)

end Mathri.Special.GammaIncInv.F64
