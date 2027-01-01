/-
The kernel for a parameter below 8 (`ker0`), its result (`KOK`), and the front factor on all its paths (`kD_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerM
public import Mathri.Special.BetaincReg.F64.Head
public import Mathri.Special.BetaincReg.F64.KerB
public import Mathri.Special.BetaincReg.F64.KerF
public import Mathri.Special.BetaincReg.F64.SmallLn
import Mathri.Special.BetaincReg.F64.KerP
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A pair, the exponent `+ 2048`, and whether the value is `I_y(B, A)` and not `I_x(A, B)`. -/
abbrev KR := Binary64 × Binary64 × BitVec 64 × Bool

/-- The recurrence from `j`, as many steps as `B` needs. -/
def dnG (b : Bool) (B β : Binary64) (y yA : Pair) : ℕ → ℕ → Pair × Pair → Pair × Pair
  | 0, _, F => F
  | n + 1, j, F => if dK (j + 1) < B then dnG b B β y yA n (j + 1) (dnS b β (dK j) y yA F) else F

/-- `I_x(A, B)` over its front factor. -/
def kF (b : Bool) (St : StF) (B : Binary64) (ap y x : Pair) (yx : Binary64) : Pair :=
  let β := B - uR B
  let yA := pMul b y ap
  let l := lamP ap β
  dnF b B yA (dnG b B β y yA 7 0 (St β l ap y yA x (l.1 * yx)))

/-- `x` is scaled for its logarithm. -/
def kxt (x : Pair) : Bool := decide (x.1 < d64 0x0df0000000000000)

/-- The exponent of the front factor. -/
noncomputable def kExit (b : Bool) (a B : Binary64) (y x lS : Pair) : Pair := frE b (cN B) (cR B) a B (lxP b (kxt x) y (pSd x (w300 (kxt x)))) lS

/-- The paths with the front factor `D = (h, l, k)`: `T` the small form's value where it holds. -/
def kR (b bo : Bool) (St : StF) (a B : Binary64) (ap y x : Pair) (yx : Binary64) (sm P : Bool) (T : Pair) (D : Binary64 × Binary64 × BitVec 64) : KR :=
  let f := if P then seF b ap B y else kF b St B ap y x yx
  let d := (D.1, D.2.1)
  let k := D.2.2
  if bo then
    let p := s8F b (t2s a B) a B x
    let x8 := x8P b x
    if sm || P then
      let w := if sm then T else pAd2 (d64 0x3ff0000000000000, d64 0) (scP k (pNeg (pMul b (pMul b d f) x8)))
      let r := pAd2 w (scP k (pMul b d p))
      (r.1, r.2, 2048#64, false)
    else
      let r := pMul b d (pAd2 p (pMul b f x8))
      (r.1, r.2, k, false)
  else
    let r := pMul b d f
    (r.1, r.2, k, P)

/-- **The kernel**, `A` at most `2^834`. -/
noncomputable def ker0 (b bo : Bool) (St : StF) (a B : Binary64) (ap y x : Pair) (yx : Binary64) : KR :=
  let lam := lamP ap B
  let R := lam.1 * yx
  if R < d64 0x4097700000000000 then
    let ys := pSd y (w300 (kt R))
    let S := pMul b lam ys
    let lS := m300 (kt R) (lg2 b S)
    let n := nC b lam
    let sm := !decide (d64 0x3ff0000000000000 < B) && !decide (d64 0x3fe0000000000000 < R)
    let X := smX b lS (lnF b B n.1) B
    let H := smB b S ys B
    if sm && !bo then
      if X.1 < d64 0xc03c000000000000 then
        let r := smI b X H
        (r.1, r.2.1, r.2.2, true)
      else
        let w := smW b X H
        (w.1, w.2, 2048#64, false)
    else
      let E := kExit b a B ys x lS
      let P := !decide ((if d64 0x3ff0000000000000 < B then B else d64 0x3fe0000000000000) < R)
      if E.1 < d64 0xc09b0c0000000000 then (d64 0, d64 0, 2048#64, P)
      else kR b bo St a B ap ys x yx sm P (smW b X H) (frD b (cN B) (cR B) B n.1 n.2 E)
  else (d64 0, d64 0, 2048#64, false)

/-- The result `r` is `V`, and good enough for `1 - V` where that is wanted (`co`). -/
def KOK (co : Bool) (r : KR) (V : ℝ) : Prop :=
  ∃ K : ℤ, (r.2.2.1.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1010 ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧ |val r.2.1| ≤ |val r.1| / 2 ^ 50 ∧
    Hb K (val r.1) ∧
    |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 679 / 100 / 2 ^ 53 * V + 1 / 2 ^ 1500 ∧
    (co = true → 1 / 2 ^ 40 ≤ 1 - V ∧ |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 703 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1500 ∧
      (31 / 50 ≤ V → |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ 640 / 100 / 2 ^ 53 * (1 - V) + 1 / 2 ^ 1500))

/-- The error of a path: at most `d` units of `2^-53`, and `t`. -/
def KS (t : ℝ) (r : KR) (V d : ℝ) : Prop := ∀ K : ℤ, (r.2.2.1.toNat : ℤ) = K + 2048 → |(val r.1 + val r.2.1) * 2 ^ K - V| ≤ d / 2 ^ 53 + t

theorem dnG_eq (b : Bool) {B β : Binary64} {y yA : Pair} {F : Pair × Pair} {m : ℕ} (fB : Fin64 B) (h0 : 0 < val β) (h1 : val β ≤ 1) (hB : val B = val β + m) :
    ∀ n j, j ≤ m → m ≤ j + n → j + n ≤ 60 → dnG b B β y yA n j (dnL b β y yA F j) = dnL b β y yA F m
  | 0, j, h, h', _ => by rw [show m = j by omega]; rfl
  | n + 1, j, h, h', h'' => by
    obtain ⟨fk, vk⟩ := dK_ok (k := j + 1) (by omega)
    have lt := lt_iff fk fB
    rw [vk, hB] at lt
    unfold dnG
    by_cases c : j < m
    · have : dK (j + 1) < B := lt.2 (by
        have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast c
        linarith only [this, h0])
      simp only [this, ite_true]
      exact dnG_eq b fB h0 h1 hB n (j + 1) c (by omega) (by omega)
    · have e : m = j := by omega
      have : ¬ dK (j + 1) < B := fun k => by
        have := lt.1 k
        rw [e] at this; push_cast at this; linarith only [this, h1]
      simp only [this, ite_false]
      rw [e]

/-- What `kD_spec` gives: `Y` is the scaled `1 - X`, and `X'` the exponent. -/
theorem kD_spec (b : Bool) {bo : Bool} {a B : Binary64} {ap y x : Pair} {yx R : Binary64} {A X : ℝ} (h : KIn bo a B ap y x yx A X) (p : KPre b B ap y R A X)
    {ys lS n E : Pair} (eys : ys = pSd y (w300 (kt R))) (elS : lS = m300 (kt R) (lg2 b (pMul b (lamP ap B) ys))) (en : n = nC b (lamP ap B))
      (eE : E = kExit b a B ys x lS) :
    (val E.1 < -1731 → frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - (1 - X) * s300 (kt R)) ≤ -1730) ∧
    (-1731 ≤ val E.1 → ∃ (K : ℤ) (G : ℝ), ((frD b (cN B) (cR B) B n.1 n.2 E).2.2.toNat : ℤ) = K + 2048 ∧ -1902 ≤ K ∧ K ≤ 1001 ∧ 1 / 2 ^ 19 ≤ G ∧ G ≤ 2 ^ 5 ∧
      Da ((ggRho (cN B) + 40) / 1000 / 2 ^ 53 * G) ((frD b (cN B) (cR B) B n.1 n.2 E).1, (frD b (cN B) (cR B) B n.1 n.2 E).2.1) G ∧
      G * 2 ^ K = (1 - (1 - X) * s300 (kt R)) ^ val a * (1 - X) ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B))) ∧
    (-1700 ≤ frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - (1 - X) * s300 (kt R)) → -1731 ≤ val E.1) ∧ ggG (cN B) A (val B) ≤ 4 ∧ Fin64 E.1 := by
  obtain ⟨c8, fC, vC, cB, Bc⟩ := cR_spec h.fB p.B0 h.B8
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 - X) * s300 (kt R) := ⟨_, rfl⟩
  have hy := p.hy
  have ny := p.ny
  have y0 := p.y0
  have y1 := p.y1
  have ty := p.ty
  have hlS := p.hlS
  rw [← eys] at hy ny hlS
  rw [← elS] at hlS
  rw [← hY] at hy y0 y1 ty ⊢
  have Yp : 0 < Y := lt_of_lt_of_le (by positivity) y0
  have x0 : 0 < 1 - Y := by linarith only [y1]
  have eA := h.eA
  have aA : val a ≤ A := by rw [eA]; split_ifs <;> linarith only
  -- `x` for `1 - Y`
  have hx : Dw 9 x (1 - Y) := by
    cases ht : kt R with
    | false =>
      have : Y = 1 - X := by rw [hY, ht]; simp [s300]
      rw [this, sub_sub_cancel]; exact h.hx.mono (by norm_num)
    | true =>
      have k := ty ht
      have k1 := mul_le_mul_of_nonneg_right h.A8 Yp.le
      have Y2 : Y ≤ 1 / 2 ^ 293 := by linarith only [k, k1, (by norm_num : (1 : ℝ) / 2 ^ 290 = 8 * (1 / 2 ^ 293))]
      have k3 : 1 - X ≤ Y := by
        have := mul_le_mul_of_nonneg_left (s300_one (kt R)) p.Y0.le
        rw [hY]; linarith only [this]
      refine (Da.to h.hx (Y := 1 - Y) (F := 1 / 2 ^ 293) (by rw [abs_of_nonneg (by linarith only [k3])]; linarith only [Y2, p.Y0])).mono ?_
      rw [abs_of_pos p.X0, abs_of_pos x0]
      linarith only [Y2, k3, p.Y0, (by norm_num : (1 : ℝ) / 2 ^ 293 ≤ 1 / 2 ^ 110)]
  -- its scaling
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x0df0000000000000) (q := 1 / 2 ^ 800) (by decide +kernel)
  push_cast at v1
  have lt := lt_iff h.hx.fh f1
  rw [v1] at lt
  obtain ⟨t, et⟩ : ∃ t, t = kxt x := ⟨_, rfl⟩
  have hd := (Dw.head hx (by norm_num)).2.2
  rw [abs_of_pos x0] at hd
  have hd := abs_le.1 hd
  have hd' := (Dw.head h.hx (by norm_num)).2.2
  rw [abs_of_pos p.X0] at hd'
  have hd' := abs_le.1 hd'
  have p800 : (1 : ℝ) / 2 ^ 1080 = 1 / 2 ^ 280 * (1 / 2 ^ 800) := by norm_num
  have q800 : (0 : ℝ) < 1 / 2 ^ 800 := by positivity
  have tT : t = true → 1 - Y ≤ 2 * (1 / 2 ^ 800) := fun c => by
    have := lt.1 (by rw [et] at c; exact of_decide_eq_true c)
    linarith only [this, hd.1, x0, q800]
  have lo : 1 / 2 * (1 / 2 ^ 1080) ≤ 1 - Y := by
    have := h.X0
    linarith only [this, hd'.1, hd.2, x0]
  have tF : t = false → 1 / 2 * (1 / 2 ^ 800) ≤ 1 - Y := fun c => by
    have := not_lt.1 fun k => absurd (lt.2 k) (of_decide_eq_false (by rw [et] at c; exact c))
    linarith only [this, hd.2, x0]
  obtain ⟨hx, nx⟩ := scU_spec t hx h.nx
    (abs_le.2 ⟨by linarith only [hd.1, x0, (by positivity : (0 : ℝ) < 2 ^ 600)], by linarith only [hd.2, Yp, (by norm_num : (2 : ℝ) ≤ 2 ^ 600)]⟩)
  have rX : Rg ((1 - Y) * s300 t) := by
    have o : (4 : ℝ) ≤ 2 ^ 890 := by norm_num
    have s0 := s300_pos t
    refine ⟨?_, ?_⟩ <;> rw [abs_of_pos (mul_pos x0 s0)]
    · cases t with
      | true =>
        have := mul_le_mul_of_nonneg_right lo s0.le
        refine le_trans ?_ this
        simp only [s300, ite_true]; norm_num
      | false => simp only [s300, Bool.false_eq_true, ite_false]; linarith only [tF rfl, (by norm_num : (1 : ℝ) / 2 ^ 890 ≤ 1 / 2 * (1 / 2 ^ 800))]
    · cases t with
      | true =>
        have := mul_le_mul_of_nonneg_right (tT rfl) s0.le
        refine this.trans ?_
        simp only [s300, ite_true]; norm_num
      | false => simp only [s300, Bool.false_eq_true, ite_false]; linarith only [Yp, o]
  have aY : val a * Y ≤ 1501 := by
    refine (mul_le_mul_of_nonneg_right aA Yp.le).trans ?_
    cases ht : kt R with
    | false => rw [hY, ht]; simp only [s300, Bool.false_eq_true, ite_false, mul_one]; exact p.aY
    | true => exact (ty ht).trans (by norm_num)
  have a1 := h.A1
  have k := frK_exp b t c8 fC vC h.fB p.B0 cB Bc h.fa h.a0 (aA.trans a1) hy ny hx nx (by norm_num) (by norm_num) (by norm_num) y0 y1 rX aY
    (fun c => (tT c).trans (by norm_num)) hlS p.lS (p.lS1.trans (by norm_num))
  rw [et] at k
  have eE' : E = frE b (cN B) (cR B) a B (lxP b (kxt x) ys (pSd x (w300 (kxt x)))) lS := eE
  rw [← eE'] at k
  obtain ⟨k1, k2⟩ := k
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = frX (cN B) (val a) (val B) (Real.logb 2 (lm A (val B) * (1 - X))) (1 - Y) := ⟨_, rfl⟩
  rw [← hΦ] at k1 k2 ⊢
  -- the head of `E`
  have h1 := k1.err
  have h2 := k1.sh
  have near : |val E.1 - Φ| ≤ 1 / 2 ^ 58 + |val E.1| / 2 ^ 50 := by
    have := (abs_sub _ _).trans (add_le_add h1 h2)
    rwa [show val E.1 + val E.2 - Φ - val E.2 = val E.1 - Φ by ring] at this
  have near := abs_le.1 near
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := nC_spec b p.hl (by norm_num) (by norm_num) (by linarith only [p.L7])
  rw [← en] at g1 g2 g3 g4 g5
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, (ggF_spec b c8 h.A8 fC vC h.fB p.B0 cB Bc g1 g2 g4 g5).2.2, k1.fh⟩
  · rw [abs_of_neg (by linarith only [c])] at near
    linarith only [near.1, c]
  · refine frK_spec b c8 h.A8 fC vC h.fB p.B0 cB Bc y1 p.Y0 g1 g2 g4 g5 (E := E) ?_ ?_ ?_
    · rw [hΦ] at k1; exact k1
    · rw [hΦ] at k2; exact k2
    · have : -1900 ≤ Φ := by
        rcases le_total 0 (val E.1) with e | e
        · rw [abs_of_nonneg e] at near; linarith only [near.2, e]
        · rw [abs_of_nonpos e] at near; linarith only [near.2, c]
      rw [hΦ] at this; exact this
  · by_contra k
    have k := not_le.1 k
    rw [abs_of_neg (by linarith only [k])] at near
    linarith only [near.1, c, k]

end Mathri.Special.BetaincReg.F64
